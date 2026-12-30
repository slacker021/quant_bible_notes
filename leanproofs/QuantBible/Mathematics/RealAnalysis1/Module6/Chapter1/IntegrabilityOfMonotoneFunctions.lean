import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 1
# Target: Theorem: Integrability of Monotone Functions
# Markdown Proof: [[Proof of the Integrability of Monotone Functions]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.9 (ISBN: 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Integrability is expressed using Mathlib's canonical `IntervalIntegrable` with respect
  to Lebesgue measure `MeasureTheory.volume`, which agrees with Riemann integrability for
  bounded functions on compact intervals.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

open MeasureTheory Set

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a non-decreasing function on a closed interval is bounded between its endpoint values.
-/
private lemma monotone_endpoint_bounds
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_mono : MonotoneOn f (Icc a b))
    (x : ℝ)
    (hx : x ∈ Icc a b) :
    f a ≤ f x ∧ f x ≤ f b := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hx.1.trans hx.2⟩
  have hb : b ∈ Icc a b := ⟨hx.1.trans hx.2, le_rfl⟩
  exact ⟨h_mono ha hx hx.1, h_mono hx hb hx.2⟩

-- Zone 5: Primary Target Theorems
/--
Establishes that every non-decreasing function on a non-degenerate compact interval `[a, b]`
is interval-integrable on `[a, b]`.
-/
theorem monotone_on_integrable
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_mono : MonotoneOn f (Icc a b)) :
    IntervalIntegrable f volume a b := by
  have h_le : a ≤ b := le_of_lt h_order
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, h_le⟩
  have hb_mem : b ∈ Icc a b := ⟨h_le, le_rfl⟩
  -- Milestone 1: Endpoint ordering gives `f a ≤ f b`.
  have h_fab : f a ≤ f b := h_mono ha_mem hb_mem h_le
  -- Milestone 2: Split on `f a = f b` (constant case) versus `f a < f b`.
  rcases eq_or_lt_of_le h_fab with h_eq | _h_lt
  · -- Case 1: `f` is constant on `[a, b]`, hence continuous and integrable.
    have h_const : ∀ x ∈ Icc a b, f x = f a := by
      intro x hx
      have h_bds := monotone_endpoint_bounds f a b h_mono x hx
      linarith
    have h_cont : ContinuousOn f (uIcc a b) := by
      rw [uIcc_of_le h_le]
      exact continuousOn_const.congr h_const
    exact h_cont.intervalIntegrable
  · -- Case 2: `f a < f b`; apply Mathlib's integrability theorem for monotone functions.
    have h_mono_u : MonotoneOn f (uIcc a b) := by
      rwa [uIcc_of_le h_le]
    exact h_mono_u.intervalIntegrable

/--
Establishes that every non-increasing function on a non-degenerate compact interval `[a, b]`
is interval-integrable on `[a, b]`, by reducing to the non-decreasing function `-f`.
-/
theorem antitone_on_integrable
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_anti : AntitoneOn f (Icc a b)) :
    IntervalIntegrable f volume a b := by
  have h_mono_neg : MonotoneOn (fun x => -f x) (Icc a b) := by
    intro x hx y hy hxy
    exact neg_le_neg (h_anti hx hy hxy)
  have h_int_neg : IntervalIntegrable (fun x => -f x) volume a b :=
    monotone_on_integrable (fun x => -f x) a b h_order h_mono_neg
  have h_eq : (fun x => -(-f x)) = f := by
    funext x
    ring
  rw [← h_eq]
  exact h_int_neg.neg

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `monotone_on_integrable` are jointly satisfiable by a
non-constant monotone function on a non-empty closed interval.
-/
lemma monotone_on_integrable_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      MonotoneOn f (Icc a b) ∧
      (Icc a b).Nonempty ∧
      (∃ t₁ ∈ Icc a b, ∃ t₂ ∈ Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨id, 0, 1, by norm_num, ?_, ?_, ?_⟩
  · intro x _hx y _hy hxy
    exact hxy
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.monotone_on_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotone_on_integrable

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.antitone_on_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms antitone_on_integrable

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.monotone_on_integrable_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotone_on_integrable_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
