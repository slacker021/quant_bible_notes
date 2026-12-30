-- Zone 1: Targeted Imports
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 2
# Target: Theorem: Interval Additivity of the Definite Integral
# Markdown Proof: [[Proof of Interval Additivity of the Definite Integral]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.12(c) (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The classical Riemann integrability predicate `f ∈ ℛ[a, b]` is expressed using
  Mathlib's canonical `IntervalIntegrable f MeasureTheory.volume a b`, and the
  definite integral is expressed using `∫ x in a..b, f x`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

open MeasureTheory Set

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for `a < c < b`, a function `f : ℝ → ℝ` is interval-integrable
on `[a, b]` if and only if it is interval-integrable on both `[a, c]` and `[c, b]`.
-/
theorem interval_integrability_iff_split
    (f : ℝ → ℝ)
    (a b c : ℝ)
    (h_ac : a < c)
    (h_cb : c < b) :
    IntervalIntegrable f volume a b ↔
      IntervalIntegrable f volume a c ∧ IntervalIntegrable f volume c b := by
  have h_ac_le : a ≤ c := le_of_lt h_ac
  have h_cb_le : c ≤ b := le_of_lt h_cb
  have h_ab_le : a ≤ b := le_trans h_ac_le h_cb_le
  constructor
  · intro h_int
    have h_sub_ac : Set.uIcc a c ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le h_ac_le, Set.uIcc_of_le h_ab_le]
      exact Set.Icc_subset_Icc_right h_cb_le
    have h_sub_cb : Set.uIcc c b ⊆ Set.uIcc a b := by
      rw [Set.uIcc_of_le h_cb_le, Set.uIcc_of_le h_ab_le]
      exact Set.Icc_subset_Icc_left h_ac_le
    exact ⟨h_int.mono_set h_sub_ac, h_int.mono_set h_sub_cb⟩
  · rintro ⟨h_int_ac, h_int_cb⟩
    exact h_int_ac.trans h_int_cb

/--
Establishes interval additivity of the definite integral: if `a < c < b` and `f`
is interval-integrable on `[a, b]`, then
`∫ x in a..b, f x = (∫ x in a..c, f x) + (∫ x in c..b, f x)`.
-/
theorem interval_additivity
    (f : ℝ → ℝ)
    (a b c : ℝ)
    (h_ac : a < c)
    (h_cb : c < b)
    (h_int : IntervalIntegrable f volume a b) :
    (∫ x in a..b, f x) = (∫ x in a..c, f x) + (∫ x in c..b, f x) := by
  have h_split : IntervalIntegrable f volume a c ∧ IntervalIntegrable f volume c b :=
    (interval_integrability_iff_split f a b c h_ac h_cb).mp h_int
  have h_add : (∫ x in a..c, f x) + (∫ x in c..b, f x) = ∫ x in a..b, f x :=
    intervalIntegral.integral_add_adjacent_intervals h_split.1 h_split.2
  calc
    (∫ x in a..b, f x) = (∫ x in a..c, f x) + (∫ x in c..b, f x) := h_add.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `interval_additivity` are jointly satisfiable by a
non-constant integrable function over a non-degenerate split interval `[0, 2]`.
-/
lemma interval_additivity_witness :
    ∃ (f : ℝ → ℝ) (a b c : ℝ),
      a < c ∧
      c < b ∧
      IntervalIntegrable f volume a b ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ ≠ f x₂) := by
  refine ⟨id, 0, 2, 1, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · exact continuous_id.intervalIntegrable 0 2
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.interval_integrability_iff_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interval_integrability_iff_split

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.interval_additivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interval_additivity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.interval_additivity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interval_additivity_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2
