import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.UnilateralDifferentialConvex

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.UnilateralDifferentialConvex
# Markdown Proof: [[Proof of Unilateral Differential Structure of Convex Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Shows that without convexity (e.g., for the concave function `f(x) = -|x|` on `Set.univ`),
-- the fundamental unilateral ordering `leftDeriv f s x ≤ rightDeriv f s x` fails strictly at `x = 0`.
/--
Demonstrates that dropping the convexity hypothesis allows `f(x) = -|x|` on `Set.univ`
to violate `leftDeriv f s 0 ≤ rightDeriv f s 0` (since `leftDeriv = 1` and `rightDeriv = -1`).
-/
lemma unilateral_convex_sensitivity_counterexample :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      IsOpen s ∧
      ∃ x ∈ s, rightDeriv f s x < leftDeriv f s x := by
  let s : Set ℝ := Set.univ
  let f : ℝ → ℝ := fun x => -|x|
  refine ⟨s, f, isOpen_univ, 0, Set.mem_univ 0, ?_⟩
  have hR : rightDeriv f s 0 = -1 := by
    have hset : rightDiffQuot f 0 '' {h : ℝ | 0 < h ∧ 0 + h ∈ s} = {-1} := by
      ext y
      constructor
      · rintro ⟨h, ⟨hh, _⟩, rfl⟩
        simp [rightDiffQuot, f, abs_of_pos hh, neg_div, div_self (ne_of_gt hh)]
      · rintro rfl
        exact ⟨1, ⟨by norm_num, Set.mem_univ _⟩, by simp [rightDiffQuot, f]⟩
    rw [rightDeriv, hset]
    simp
  have hL : leftDeriv f s 0 = 1 := by
    have hset : leftDiffQuot f 0 '' {k : ℝ | 0 < k ∧ 0 - k ∈ s} = {1} := by
      ext y
      constructor
      · rintro ⟨k, ⟨hk, _⟩, rfl⟩
        simp [leftDiffQuot, f, abs_of_pos hk, div_self (ne_of_gt hk)]
      · rintro rfl
        exact ⟨1, ⟨by norm_num, Set.mem_univ _⟩, by simp [leftDiffQuot, f]⟩
    rw [leftDeriv, hset]
    simp
  rw [hR, hL]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hconv : ConvexOn ℝ s f) : True := by
  have _ : IsOpen s ∧ ConvexOn ℝ s f := ⟨hs_open, hconv⟩
  fail_if_success
    (have _ : ¬ {x ∈ s | leftDeriv f s x < rightDeriv f s x}.Countable := by aesop)
  fail_if_success
    (have _ : ¬ {x ∈ s | leftDeriv f s x < rightDeriv f s x}.Countable := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.unilateral_convex_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unilateral_convex_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
