import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.MinkowskisNormTriangleInequality

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.MinkowskisNormTriangleInequality
# Markdown Proof: [[Proof of Minkowski's Norm Triangle Inequality]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `1 ≤ p` premise (taking `p = 1/2`) and exhibits nonnegative vectors on `Fin 2`
-- for which the standard Minkowski triangle inequality fails strictly.
/--
Demonstrates that removing `1 ≤ p` from `minkowskis_norm_triangle_inequality` admits
nonnegative vectors that violate the standard upper-bound inequality.
-/
lemma minkowskis_norm_triangle_inequality_sensitivity_counterexample :
    ∃ (s : Finset (Fin 2)) (x y : Fin 2 → ℝ) (p : ℝ),
      0 < p ∧
      (∀ i ∈ s, 0 ≤ x i) ∧
      (∀ i ∈ s, 0 ≤ y i) ∧
      (∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p) <
        (∑ i ∈ s, (x i + y i) ^ p) ^ (1 / p) := by
  refine ⟨Finset.univ, ![1, 0], ![0, 1], (1 / 2 : ℝ), by norm_num, ?_, ?_, ?_⟩
  · intro i _
    fin_cases i <;> norm_num
  · intro i _
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {ι : Type*}
    (s : Finset ι)
    (x y : ι → ℝ)
    (p : ℝ)
    (hp : 1 ≤ p)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, 0 ≤ y i) : True := by
  have _ : 1 ≤ p ∧ (∀ i ∈ s, 0 ≤ x i) ∧ (∀ i ∈ s, 0 ≤ y i) := ⟨hp, hx, hy⟩
  fail_if_success
    (have _ :
        ¬ ((∑ i ∈ s, (x i + y i) ^ p) ^ (1 / p) ≤
          (∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p)) := by
      aesop)
  fail_if_success
    (have _ :
        ¬ ((∑ i ∈ s, (x i + y i) ^ p) ^ (1 / p) ≤
          (∑ i ∈ s, x i ^ p) ^ (1 / p) + (∑ i ∈ s, y i ^ p) ^ (1 / p)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.minkowskis_norm_triangle_inequality_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minkowskis_norm_triangle_inequality_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
