/-
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.NecessityOfBoundedness
# Markdown Proof: [[Proof of the Necessity of Boundedness for Riemann Integrability]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.NecessityOfBoundedness

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the Riemann integrability premise `h_int` and exhibits an unbounded
-- function on the non-degenerate interval `[0, 1]`.
/--
Demonstrates that removing the Riemann integrability hypothesis admits an
unbounded function on `[0, 1]`, namely `fun x => if x = 0 then 0 else 1 / x`.
-/
lemma necessity_of_boundedness_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ¬ (∃ M : ℝ, ∀ y ∈ Set.Icc a b, |f y| ≤ M) := by
  refine ⟨fun x => if x = 0 then 0 else 1 / x, 0, 1, by norm_num, ?_⟩
  rintro ⟨M, hM⟩
  let B : ℝ := max M 0 + 1
  have hB_pos : 0 < B := by positivity
  let y : ℝ := 1 / (B + 1)
  have hy_pos : 0 < y := by positivity
  have hy_le_one : y ≤ 1 := by
    rw [div_le_one (by linarith : 0 < B + 1)]
    linarith
  have hy_mem : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hy_pos, hy_le_one⟩
  have h_bound := hM y hy_mem
  have hy_ne : y ≠ 0 := ne_of_gt hy_pos
  have h_val : |if y = 0 then 0 else 1 / y| = B + 1 := by
    rw [ite_eq_right hy_ne]
    simp only [y, one_div_one_div]
    exact abs_of_pos (by linarith : 0 < B + 1)
  rw [h_val] at h_bound
  have hM_le : M ≤ max M 0 := le_max_left M 0
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b I : ℝ)
    (h_order : a < b)
    (h_int : HasRiemannIntegral f a b I) : True := by
  have _ := And.intro h_order h_int
  fail_if_success
    (have _ : ¬ (∃ M : ℝ, ∀ y ∈ Set.Icc a b, |f y| ≤ M) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ M : ℝ, ∀ y ∈ Set.Icc a b, |f y| ≤ M) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.necessity_of_boundedness_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms necessity_of_boundedness_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
