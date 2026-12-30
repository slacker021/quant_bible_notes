-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 2
# Target: Theorem: Generalized First Mean-Value Theorem for Integrals
# Markdown Proof: [[Proof of the Generalized First Mean-Value Theorem for Integrals]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 6
  (ISBN: 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  In Mathlib's `MeasureTheory.intervalIntegral`, Riemann integrability on `[a, b]` is expressed as
  `IntervalIntegrable f MeasureTheory.volume a b`. Because Mathlib's `IntervalIntegrable` does not
  automatically imply pointwise boundedness (unlike classical Riemann integrability), the bounded
  form explicitly exposes `BddBelow (f '' Icc a b)`, `BddAbove (f '' Icc a b)`, and
  `IntervalIntegrable (fun x => f x * g x) volume a b` as atomic premises. In the continuous form,
  boundedness is derived directly from `ContinuousOn f (Icc a b)` via compactness of `[a, b]`.
  Additional Lean-only technical typeclasses: None (canonical `MeasureTheory.volume` on `ℝ`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

open MeasureTheory Set

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the weighted integral bounds when the weight function is non-negative
on `[a, b]`, yielding `m * ∫ g ≤ ∫ f * g ≤ M * ∫ g`.
-/
private lemma weighted_integral_bounds_nonneg
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_int_g : IntervalIntegrable g volume a b)
    (h_int_fg : IntervalIntegrable (fun x => f x * g x) volume a b)
    (h_bdd_below : BddBelow (f '' Icc a b))
    (h_bdd_above : BddAbove (f '' Icc a b))
    (h_nonneg : ∀ x ∈ Icc a b, 0 ≤ g x) :
    sInf (f '' Icc a b) * (∫ x in a..b, g x) ≤ (∫ x in a..b, f x * g x) ∧
    (∫ x in a..b, f x * g x) ≤ sSup (f '' Icc a b) * (∫ x in a..b, g x) := by
  have h_le : a ≤ b := le_of_lt h_order
  set m : ℝ := sInf (f '' Icc a b)
  set M : ℝ := sSup (f '' Icc a b)
  have h_lower : ∀ x ∈ Icc a b, m * g x ≤ f x * g x := by
    intro x hx
    have h_m_le : m ≤ f x := csInf_le h_bdd_below ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_right h_m_le (h_nonneg x hx)
  have h_upper : ∀ x ∈ Icc a b, f x * g x ≤ M * g x := by
    intro x hx
    have h_le_M : f x ≤ M := le_csSup h_bdd_above ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_right h_le_M (h_nonneg x hx)
  have h_int_mg : IntervalIntegrable (fun x => m * g x) volume a b := h_int_g.const_mul m
  have h_int_Mg : IntervalIntegrable (fun x => M * g x) volume a b := h_int_g.const_mul M
  constructor
  · calc
      m * (∫ x in a..b, g x) = ∫ x in a..b, m * g x :=
        (intervalIntegral.integral_const_mul m g).symm
      _ ≤ ∫ x in a..b, f x * g x := intervalIntegral.integral_mono_on h_le h_int_mg h_int_fg h_lower
  · calc
      ∫ x in a..b, f x * g x ≤ ∫ x in a..b, M * g x :=
        intervalIntegral.integral_mono_on h_le h_int_fg h_int_Mg h_upper
      _ = M * (∫ x in a..b, g x) := intervalIntegral.integral_const_mul M g

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the bounded form of the Generalized First Mean-Value Theorem for a
non-negative weight function `g` on a non-degenerate compact interval `[a, b]`.
-/
theorem generalized_first_mvt_nonneg
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_int_g : IntervalIntegrable g volume a b)
    (h_int_fg : IntervalIntegrable (fun x => f x * g x) volume a b)
    (h_bdd_below : BddBelow (f '' Icc a b))
    (h_bdd_above : BddAbove (f '' Icc a b))
    (h_nonneg : ∀ x ∈ Icc a b, 0 ≤ g x) :
    ∃ μ ∈ Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)),
      (∫ x in a..b, f x * g x) = μ * (∫ x in a..b, g x) := by
  have h_le : a ≤ b := le_of_lt h_order
  set m : ℝ := sInf (f '' Icc a b)
  set M : ℝ := sSup (f '' Icc a b)
  have h_bounds := weighted_integral_bounds_nonneg f g a b h_order h_int_g h_int_fg
    h_bdd_below h_bdd_above h_nonneg
  have h_int_g_nonneg : 0 ≤ ∫ x in a..b, g x :=
    intervalIntegral.integral_nonneg h_le h_nonneg
  have h_m_le_M : m ≤ M := by
    have h_mem_a : a ∈ Icc a b := ⟨le_rfl, h_le⟩
    exact le_trans (csInf_le h_bdd_below ⟨a, h_mem_a, rfl⟩) (le_csSup h_bdd_above ⟨a, h_mem_a, rfl⟩)
  by_cases h_zero : (∫ x in a..b, g x) = 0
  · refine ⟨m, ⟨le_rfl, h_m_le_M⟩, ?_⟩
    have h_fg_zero : (∫ x in a..b, f x * g x) = 0 := by
      have h1 := h_bounds.1
      have h2 := h_bounds.2
      rw [h_zero] at h1 h2
      linarith
    rw [h_fg_zero, h_zero, mul_zero]
  · have h_pos : 0 < ∫ x in a..b, g x := lt_of_le_of_ne h_int_g_nonneg (Ne.symm h_zero)
    set μ : ℝ := (∫ x in a..b, f x * g x) / (∫ x in a..b, g x)
    refine ⟨μ, ⟨?_, ?_⟩, ?_⟩
    · exact (le_div_iff₀ h_pos).mpr h_bounds.1
    · exact (div_le_iff₀ h_pos).mpr h_bounds.2
    · exact (div_mul_cancel₀ (∫ x in a..b, f x * g x) h_zero).symm

/--
Establishes the bounded form of the Generalized First Mean-Value Theorem for any
weight function `g` that does not change sign on `[a, b]`.
-/
theorem generalized_first_mvt_bounded
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_int_g : IntervalIntegrable g volume a b)
    (h_int_fg : IntervalIntegrable (fun x => f x * g x) volume a b)
    (h_bdd_below : BddBelow (f '' Icc a b))
    (h_bdd_above : BddAbove (f '' Icc a b))
    (h_sign : (∀ x ∈ Icc a b, 0 ≤ g x) ∨ (∀ x ∈ Icc a b, g x ≤ 0)) :
    ∃ μ ∈ Icc (sInf (f '' Icc a b)) (sSup (f '' Icc a b)),
      (∫ x in a..b, f x * g x) = μ * (∫ x in a..b, g x) := by
  rcases h_sign with h_nonneg | h_nonpos
  · exact generalized_first_mvt_nonneg f g a b h_order h_int_g h_int_fg
      h_bdd_below h_bdd_above h_nonneg
  · let g_tilde : ℝ → ℝ := fun x => -g x
    have h_tilde_nonneg : ∀ x ∈ Icc a b, 0 ≤ g_tilde x := fun x hx => neg_nonneg.mpr (h_nonpos x hx)
    have h_int_tilde : IntervalIntegrable g_tilde volume a b := h_int_g.neg
    have h_int_f_tilde : IntervalIntegrable (fun x => f x * g_tilde x) volume a b := by
      have h_eq : (fun x => f x * g_tilde x) = (fun x => -(f x * g x)) := by
        ext x
        simp [g_tilde]
      rw [h_eq]
      exact h_int_fg.neg
    rcases generalized_first_mvt_nonneg f g_tilde a b h_order h_int_tilde h_int_f_tilde
      h_bdd_below h_bdd_above h_tilde_nonneg with ⟨μ, hμ, h_eq⟩
    refine ⟨μ, hμ, ?_⟩
    have h_lhs : (∫ x in a..b, f x * g_tilde x) = -(∫ x in a..b, f x * g x) := by
      have h_fun : (fun x => f x * g_tilde x) = (fun x => -(f x * g x)) := by
        ext x
        simp [g_tilde]
      rw [h_fun, intervalIntegral.integral_neg]
    have h_rhs : (∫ x in a..b, g_tilde x) = -(∫ x in a..b, g x) :=
      intervalIntegral.integral_neg
    rw [h_lhs, h_rhs] at h_eq
    linarith

/--
Establishes the continuous form of the Generalized First Mean-Value Theorem: when `f`
is continuous on `[a, b]` and `g` does not change sign on `[a, b]`, there exists
`ξ ∈ [a, b]` such that `∫ x in a..b, f x * g x = f ξ * ∫ x in a..b, g x`.
-/
theorem generalized_first_mvt_continuous
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Icc a b))
    (h_int_g : IntervalIntegrable g volume a b)
    (h_int_fg : IntervalIntegrable (fun x => f x * g x) volume a b)
    (h_sign : (∀ x ∈ Icc a b, 0 ≤ g x) ∨ (∀ x ∈ Icc a b, g x ≤ 0)) :
    ∃ ξ ∈ Icc a b, (∫ x in a..b, f x * g x) = f ξ * (∫ x in a..b, g x) := by
  have h_nonempty : (Icc a b).Nonempty := ⟨a, le_rfl, le_of_lt h_order⟩
  have h_bdd_below : BddBelow (f '' Icc a b) := isCompact_Icc.bddBelow_image h_cont
  have h_bdd_above : BddAbove (f '' Icc a b) := isCompact_Icc.bddAbove_image h_cont
  rcases generalized_first_mvt_bounded f g a b h_order h_int_g h_int_fg
    h_bdd_below h_bdd_above h_sign with ⟨μ, hμ, h_eq⟩
  obtain ⟨x_min, hx_min, hx_min_val⟩ := isCompact_Icc.exists_isMinOn h_nonempty h_cont
  obtain ⟨x_max, hx_max, hx_max_val⟩ := isCompact_Icc.exists_isMaxOn h_nonempty h_cont
  have h_min_eq : f x_min = sInf (f '' Icc a b) := by
    apply le_antisymm
    · apply le_csInf (h_nonempty.image f)
      rintro _ ⟨x, hx, rfl⟩
      exact hx_min_val hx
    · exact csInf_le h_bdd_below ⟨x_min, hx_min, rfl⟩
  have h_max_eq : f x_max = sSup (f '' Icc a b) := by
    apply le_antisymm
    · exact le_csSup h_bdd_above ⟨x_max, hx_max, rfl⟩
    · apply csSup_le (h_nonempty.image f)
      rintro _ ⟨x, hx, rfl⟩
      exact hx_max_val hx
  have h_μ_between : μ ∈ Icc (f x_min) (f x_max) := by
    rw [h_min_eq, h_max_eq]
    exact hμ
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ : ∃ ξ ∈ Icc a b, f ξ = μ := by
    by_cases h_cmp : x_min ≤ x_max
    · have h_sub : Icc x_min x_max ⊆ Icc a b :=
        Icc_subset_Icc hx_min.1 hx_max.2
      have h_iv := intermediate_value_Icc h_cmp (h_cont.mono h_sub) h_μ_between
      rcases h_iv with ⟨ξ, hξ, hξ_eq⟩
      exact ⟨ξ, h_sub hξ, hξ_eq⟩
    · have h_cmp' : x_max ≤ x_min := le_of_not_ge h_cmp
      have h_sub : Icc x_max x_min ⊆ Icc a b :=
        Icc_subset_Icc hx_max.1 hx_min.2
      have h_iv := intermediate_value_Icc' h_cmp' (h_cont.mono h_sub) h_μ_between
      rcases h_iv with ⟨ξ, hξ, hξ_eq⟩
      exact ⟨ξ, h_sub hξ, hξ_eq⟩
  refine ⟨ξ, hξ_mem, ?_⟩
  rw [hξ_eq]
  exact h_eq

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `generalized_first_mvt_continuous` (and hence the
bounded form) are jointly satisfiable by non-constant functions on `[0, 1]`.
-/
lemma generalized_first_mvt_witness :
    ∃ (f g : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Icc a b) ∧
      IntervalIntegrable g volume a b ∧
      IntervalIntegrable (fun x => f x * g x) volume a b ∧
      ((∀ x ∈ Icc a b, 0 ≤ g x) ∨ (∀ x ∈ Icc a b, g x ≤ 0)) ∧
      (Icc a b).Nonempty ∧
      (∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨fun x => x, fun x => x, 0, 1, by norm_num, continuousOn_id, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_id.intervalIntegrable_of_Icc (by norm_num)
  · exact (continuousOn_id.mul continuousOn_id).intervalIntegrable_of_Icc (by norm_num)
  · exact Or.inl fun x hx => hx.1
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.generalized_first_mvt_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_first_mvt_nonneg

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.generalized_first_mvt_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_first_mvt_bounded

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.generalized_first_mvt_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_first_mvt_continuous

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.generalized_first_mvt_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_first_mvt_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2
