import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 2
# Target: Theorem 1 & Theorem 2: First Mean-Value Theorem for Integrals
# Markdown Proof: [[Proof of the First Mean-Value Theorem for Integrals]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.12 (ISBN: 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  In Theorem 1, Riemann integrability on `[a, b]` is formalized as `IntervalIntegrable f volume a b`
  together with explicit `BddBelow (f '' Icc a b)` and `BddAbove (f '' Icc a b)` guards so that
  `sInf (f '' Icc a b)` and `sSup (f '' Icc a b)` denote true extrema rather than total-function
  defaults. In Theorem 2, continuity on `[a, b]` implies boundedness and interval integrability,
  so only `a < b` and `ContinuousOn f (Icc a b)` are assumed.
  Additional Lean-only technical typeclasses: None (canonical `MeasureTheory.volume` on `ℝ`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

open MeasureTheory Set

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Theorem1

/--
Establishes the Average Value Form of the First Mean-Value Theorem for Integrals:
for a bounded, interval-integrable function `f` on `[a, b]` with `a < b`, the average
value `μ = (b - a)⁻¹ * ∫ x in a..b, f x` lies in `[m, M]` where `m = inf f` and
`M = sup f` on `[a, b]`, and satisfies `∫ x in a..b, f x = μ * (b - a)`.
-/
theorem first_mean_value_theorem_average_form
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_bdd_below : BddBelow (f '' Icc a b))
    (h_bdd_above : BddAbove (f '' Icc a b))
    (h_int : IntervalIntegrable f volume a b) :
    let m := sInf (f '' Icc a b)
    let M := sSup (f '' Icc a b)
    let μ := (b - a)⁻¹ * ∫ x in a..b, f x
    m ≤ μ ∧ μ ≤ M ∧ ∫ x in a..b, f x = μ * (b - a) := by
  intro m M μ
  have h_le : a ≤ b := le_of_lt h_order
  have h_len_pos : 0 < b - a := sub_pos.mpr h_order
  have h_len_ne : b - a ≠ 0 := ne_of_gt h_len_pos
  -- Milestone 1: Pointwise bounds `m ≤ f x ≤ M` for all `x ∈ [a, b]`.
  have h_lower : ∀ x ∈ Icc a b, m ≤ f x := by
    intro x hx
    exact csInf_le h_bdd_below ⟨x, hx, rfl⟩
  have h_upper : ∀ x ∈ Icc a b, f x ≤ M := by
    intro x hx
    exact le_csSup h_bdd_above ⟨x, hx, rfl⟩
  -- Milestone 2: Integrate the constant and function bounds across `[a, b]`.
  have h_int_lower : ∫ _ in a..b, m ≤ ∫ x in a..b, f x :=
    intervalIntegral.integral_mono_on h_le intervalIntegrable_const h_int h_lower
  have h_int_upper : ∫ x in a..b, f x ≤ ∫ _ in a..b, M :=
    intervalIntegral.integral_mono_on h_le h_int intervalIntegrable_const h_upper
  have h_m_bound : m * (b - a) ≤ ∫ x in a..b, f x := by
    have h_const : ∫ _ in a..b, m = (b - a) * m := intervalIntegral.integral_const m
    linarith
  have h_M_bound : ∫ x in a..b, f x ≤ M * (b - a) := by
    have h_const : ∫ _ in a..b, M = (b - a) * M := intervalIntegral.integral_const M
    linarith
  -- Milestone 3: Divide by `b - a > 0` to bound the average value `μ`.
  have h_inv_pos : 0 < (b - a)⁻¹ := inv_pos.mpr h_len_pos
  have h_mu_lower : m ≤ μ := by
    have := mul_le_mul_of_nonneg_left h_m_bound (le_of_lt h_inv_pos)
    have h_eq : (b - a)⁻¹ * (m * (b - a)) = m := by field_simp [h_len_ne]
    linarith
  have h_mu_upper : μ ≤ M := by
    have := mul_le_mul_of_nonneg_left h_M_bound (le_of_lt h_inv_pos)
    have h_eq : (b - a)⁻¹ * (M * (b - a)) = M := by field_simp [h_len_ne]
    linarith
  -- Milestone 4: Recover the integral identity by multiplying `μ` by `b - a`.
  have h_eq : ∫ x in a..b, f x = μ * (b - a) := by
    dsimp [μ]
    field_simp [h_len_ne]
  exact ⟨h_mu_lower, h_mu_upper, h_eq⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `first_mean_value_theorem_average_form` are jointly
satisfiable by a non-constant function on a non-empty compact interval.
-/
lemma first_mean_value_theorem_average_form_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      BddBelow (f '' Icc a b) ∧
      BddAbove (f '' Icc a b) ∧
      IntervalIntegrable f volume a b ∧
      (Icc a b).Nonempty ∧
      (∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨fun t => t, 0, 1, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCompact_Icc.image continuous_id |>.bddBelow
  · exact isCompact_Icc.image continuous_id |>.bddAbove
  · exact continuousOn_id.intervalIntegrable_of_Icc (by norm_num)
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

end Theorem1

section Theorem2

/--
Establishes the Continuous Form of the First Mean-Value Theorem for Integrals:
for a continuous function `f` on `[a, b]` with `a < b`, there exists `ξ ∈ [a, b]`
such that `∫ x in a..b, f x = f ξ * (b - a)`.
-/
theorem first_mean_value_theorem_continuous_form
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Icc a b)) :
    ∃ ξ ∈ Icc a b, ∫ x in a..b, f x = f ξ * (b - a) := by
  have h_le : a ≤ b := le_of_lt h_order
  have h_nonempty : (Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr h_le⟩
  have h_compact : IsCompact (Icc a b) := isCompact_Icc
  have h_bdd_below : BddBelow (f '' Icc a b) := (h_compact.image_of_continuousOn h_cont).bddBelow
  have h_bdd_above : BddAbove (f '' Icc a b) := (h_compact.image_of_continuousOn h_cont).bddAbove
  have h_int : IntervalIntegrable f volume a b := h_cont.intervalIntegrable_of_Icc h_le
  -- Milestone 1: Apply Theorem 1 to bound the average value `μ` between `m` and `M`.
  set m := sInf (f '' Icc a b)
  set M := sSup (f '' Icc a b)
  set μ := (b - a)⁻¹ * ∫ x in a..b, f x
  obtain ⟨h_mu_lower, h_mu_upper, h_avg_eq⟩ :=
    first_mean_value_theorem_average_form f a b h_order h_bdd_below h_bdd_above h_int
  -- Milestone 2: Extreme Value Theorem yields points attaining `m` and `M` on `[a, b]`.
  obtain ⟨x_min, hx_min, h_fmin⟩ := h_compact.exists_isMinOn h_nonempty h_cont
  obtain ⟨x_max, hx_max, h_fmax⟩ := h_compact.exists_isMaxOn h_nonempty h_cont
  have h_val_min : f x_min = m :=
    le_antisymm
      (le_csInf (h_nonempty.image f) fun y ⟨x, hx, hfx⟩ => hfx ▸ h_fmin hx)
      (csInf_le h_bdd_below ⟨x_min, hx_min, rfl⟩)
  have h_val_max : f x_max = M :=
    le_antisymm
      (le_csSup h_bdd_above ⟨x_max, hx_max, rfl⟩)
      (csSup_le (h_nonempty.image f) fun y ⟨x, hx, hfx⟩ => hfx ▸ h_fmax hx)
  -- Milestone 3: Apply the Intermediate Value Theorem on `[min x_min x_max, max x_min x_max]`.
  have h_mem_image : μ ∈ f '' Icc a b := by
    have h_conn : IsPreconnected (Icc a b) := isPreconnected_Icc
    have h_img_conn : IsPreconnected (f '' Icc a b) := h_conn.image f h_cont
    exact h_img_conn.Icc_subset ⟨x_min, hx_min, h_val_min⟩ ⟨x_max, hx_max, h_val_max⟩
      ⟨h_mu_lower, h_mu_upper⟩
  obtain ⟨ξ, hξ, hfξ⟩ := h_mem_image
  -- Milestone 4: Substitute `f ξ = μ` into the average-value identity.
  exact ⟨ξ, hξ, by rw [hfξ, h_avg_eq]⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `first_mean_value_theorem_continuous_form` are jointly
satisfiable by a non-constant continuous function on a non-empty compact interval.
-/
lemma first_mean_value_theorem_continuous_form_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Icc a b) ∧
      (Icc a b).Nonempty ∧
      (∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨fun t => t, 0, 1, by norm_num, continuousOn_id, ?_, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

end Theorem2

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.first_mean_value_theorem_average_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_mean_value_theorem_average_form

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.first_mean_value_theorem_average_form_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_mean_value_theorem_average_form_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.first_mean_value_theorem_continuous_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_mean_value_theorem_continuous_form

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.first_mean_value_theorem_continuous_form_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_mean_value_theorem_continuous_form_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2
