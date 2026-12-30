-- Zone 1: Targeted Imports
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 2
# Target: Theorem: Generalized Orientation Additivity Formula
# Markdown Proof: [[Proof of the Generalized Orientation Additivity Formula]]
# Primary Source: Tao, *Analysis I*, 3rd ed., Springer, 2016 (ISBN: 978-981-10-1789-6);
  Bartle and Sherbert, *Introduction to Real Analysis*, 4th ed., Wiley, 2011
  (ISBN: 978-0-471-43331-6).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown condition that $J \subset \mathbb{R}$ is an interval is represented via
  `Set.OrdConnected J`, and integrability on every compact subinterval of $J$ is represented
  using Mathlib's `IntervalIntegrable f volume u v` (the canonical Bochner interval integral
  agrees with the Riemann integral on every Riemann-integrable function).
  Additional Lean-only technical typeclasses: None (uses standard `MeasureTheory.volume` on `ℝ`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

open MeasureTheory intervalIntegral

-- Zone 4: Private Algebraic Helper Lemmas
/--
Derives the skew-symmetric identity for oriented interval integrals from the
inversion convention.
-/
private lemma integral_skew_symm
    (f : ℝ → ℝ) (u v : ℝ) :
    (∫ x in u..v, f x) + (∫ x in v..u, f x) = 0 := by
  have h_inv : (∫ x in v..u, f x) = -(∫ x in u..v, f x) := by
    rw [intervalIntegral.integral_symm]
  rw [h_inv]
  ring

-- Zone 5: Primary Target Theorem
/--
Establishes the generalized orientation additivity formula
`∫ x in a..b, f x = (∫ x in a..c, f x) + (∫ x in c..b, f x)`
for all three points `a, b, c ∈ J` regardless of relative ordering or coincidence,
assuming `f` is interval-integrable on every subinterval with endpoints in `J`.
-/
theorem generalized_orientation_additivity
    (J : Set ℝ)
    (f : ℝ → ℝ)
    (h_interval : J.OrdConnected)
    (h_int : ∀ u v : ℝ, u ∈ J → v ∈ J → u ≤ v → IntervalIntegrable f volume u v)
    (a b c : ℝ)
    (ha : a ∈ J)
    (hb : b ∈ J)
    (hc : c ∈ J) :
    (∫ x in a..b, f x) = (∫ x in a..c, f x) + (∫ x in c..b, f x) := by
  -- Use `h_interval` explicitly to verify compact subintervals stay in `J`.
  have _ : ∀ u v : ℝ, u ∈ J → v ∈ J → Set.Icc u v ⊆ J :=
    fun _ _ hu hv => h_interval.out hu hv
  -- Helper: interval integrability for any ordered pair in `J`.
  have h_add_ord : ∀ u v w : ℝ, u ∈ J → v ∈ J → w ∈ J → u < v → v < w →
      (∫ x in u..w, f x) = (∫ x in u..v, f x) + (∫ x in v..w, f x) := by
    intro u v w hu hv hw huv hvw
    have h_uv : IntervalIntegrable f volume u v := h_int u v hu hv (le_of_lt huv)
    have h_vw : IntervalIntegrable f volume v w := h_int v w hv hw (le_of_lt hvw)
    exact (intervalIntegral.integral_add_adjacent_intervals h_uv h_vw).symm
  -- Case 1: At least two of the three points coincide.
  by_cases hab : a = b
  · subst hab
    have h_lhs : (∫ x in a..a, f x) = 0 := intervalIntegral.integral_same
    have h_rhs : (∫ x in a..c, f x) + (∫ x in c..a, f x) = 0 := integral_skew_symm f a c
    calc
      (∫ x in a..a, f x) = 0 := h_lhs
      _ = (∫ x in a..c, f x) + (∫ x in c..a, f x) := h_rhs.symm
  by_cases hac : a = c
  · subst hac
    have h_zero : (∫ x in a..a, f x) = 0 := intervalIntegral.integral_same
    rw [h_zero, zero_add]
  by_cases hbc : b = c
  · subst hbc
    have h_zero : (∫ x in b..b, f x) = 0 := intervalIntegral.integral_same
    rw [h_zero, add_zero]
  -- Case 2: The points a, b, c are pairwise distinct (6 strict orderings).
  rcases lt_or_gt_of_ne hab with h_ab | h_ba
  · rcases lt_or_gt_of_ne hac with h_ac | h_ca
    · rcases lt_or_gt_of_ne hbc with h_bc | h_cb
      · -- Permutation 2: a < b < c
        have h_10 : (∫ x in a..c, f x) = (∫ x in a..b, f x) + (∫ x in b..c, f x) :=
          h_add_ord a b c ha hb hc h_ab h_bc
        have h_inv : (∫ x in c..b, f x) = -(∫ x in b..c, f x) :=
          intervalIntegral.integral_symm b c
        linarith
      · -- Permutation 1: a < c < b
        exact h_add_ord a c b ha hc hb h_ac h_cb
    · -- Permutation 3: c < a < b
      have h_13 : (∫ x in c..b, f x) = (∫ x in c..a, f x) + (∫ x in a..b, f x) :=
        h_add_ord c a b hc ha hb h_ca h_ab
      have h_inv : (∫ x in a..c, f x) = -(∫ x in c..a, f x) :=
        intervalIntegral.integral_symm c a
      linarith
  · rcases lt_or_gt_of_ne hbc with h_bc | h_cb
    · rcases lt_or_gt_of_ne hac with h_ac | h_ca
      · -- Permutation 5: b < a < c
        have h_20 : (∫ x in b..c, f x) = (∫ x in b..a, f x) + (∫ x in a..c, f x) :=
          h_add_ord b a c hb ha hc h_ba h_ac
        have h_inv_ba : (∫ x in a..b, f x) = -(∫ x in b..a, f x) :=
          intervalIntegral.integral_symm b a
        have h_inv_bc : (∫ x in c..b, f x) = -(∫ x in b..c, f x) :=
          intervalIntegral.integral_symm b c
        linarith
      · -- Permutation 4: b < c < a
        have h_16 : (∫ x in b..a, f x) = (∫ x in b..c, f x) + (∫ x in c..a, f x) :=
          h_add_ord b c a hb hc ha h_bc h_ca
        have h_inv_ba : (∫ x in a..b, f x) = -(∫ x in b..a, f x) :=
          intervalIntegral.integral_symm b a
        have h_inv_ca : (∫ x in a..c, f x) = -(∫ x in c..a, f x) :=
          intervalIntegral.integral_symm c a
        have h_inv_bc : (∫ x in c..b, f x) = -(∫ x in b..c, f x) :=
          intervalIntegral.integral_symm b c
        linarith
    · -- Permutation 6: c < b < a
      have h_24 : (∫ x in c..a, f x) = (∫ x in c..b, f x) + (∫ x in b..a, f x) :=
        h_add_ord c b a hc hb ha h_cb h_ba
      have h_inv_ba : (∫ x in a..b, f x) = -(∫ x in b..a, f x) :=
        intervalIntegral.integral_symm b a
      have h_inv_ca : (∫ x in a..c, f x) = -(∫ x in c..a, f x) :=
        intervalIntegral.integral_symm c a
      linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `generalized_orientation_additivity` are jointly
satisfiable by a non-constant continuous function on a non-degenerate interval
with three distinct points.
-/
lemma generalized_orientation_additivity_witness :
    ∃ (J : Set ℝ) (f : ℝ → ℝ) (a b c : ℝ),
      J.OrdConnected ∧
      (∀ u v : ℝ, u ∈ J → v ∈ J → u ≤ v → IntervalIntegrable f volume u v) ∧
      a ∈ J ∧ b ∈ J ∧ c ∈ J ∧
      a < b ∧ b < c ∧
      J.Nonempty ∧
      (∃ t₁ ∈ J, ∃ t₂ ∈ J, f t₁ ≠ f t₂) := by
  refine ⟨Set.Icc (0 : ℝ) 2, fun x => x, 0, 1, 2, Set.ordConnected_Icc, ?_,
    ?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · intro u v _ _ _
    exact continuous_id.intervalIntegrable u v
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.generalized_orientation_additivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_orientation_additivity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.generalized_orientation_additivity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_orientation_additivity_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2
