import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.HoldersDiscreteInequality

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.HoldersDiscreteInequality
# Markdown Proof: [[Proof of Hölder's Discrete Summation Inequality]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `1 < p` premise (taking `p = 1/2, q = -1`, which satisfies `1/p + 1/q = 1`)
-- and exhibits positive vectors on `Fin 2` for which the `p > 1` inequality fails strictly.
/--
Demonstrates that removing `1 < p` from `holders_discrete_inequality` admits positive
vectors satisfying `1 / p + 1 / q = 1` that violate the standard upper-bound inequality.
-/
lemma holders_discrete_inequality_sensitivity_counterexample :
    ∃ (s : Finset (Fin 2)) (x y : Fin 2 → ℝ) (p q : ℝ),
      1 / p + 1 / q = 1 ∧
      (∀ i ∈ s, 0 ≤ x i) ∧
      (∀ i ∈ s, 0 ≤ y i) ∧
      (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q) <
        ∑ i ∈ s, x i * y i := by
  refine ⟨Finset.univ, ![1, 1], ![1, 4], (1 / 2 : ℝ), (-1 : ℝ), by norm_num, ?_, ?_, ?_⟩
  · intro i _
    fin_cases i <;> norm_num
  · intro i _
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two, Real.rpow_neg_one]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {ι : Type*}
    (s : Finset ι)
    (x y : ι → ℝ)
    (p q : ℝ)
    (hp : 1 < p)
    (hpq : 1 / p + 1 / q = 1)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hy : ∀ i ∈ s, 0 ≤ y i) : True := by
  have _ : 1 < p ∧ 1 / p + 1 / q = 1 ∧ (∀ i ∈ s, 0 ≤ x i) ∧ (∀ i ∈ s, 0 ≤ y i) :=
    ⟨hp, hpq, hx, hy⟩
  fail_if_success
    (have _ :
        ¬ (∑ i ∈ s, x i * y i ≤
          (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q)) := by
      aesop)
  fail_if_success
    (have _ :
        ¬ (∑ i ∈ s, x i * y i ≤
          (∑ i ∈ s, x i ^ p) ^ (1 / p) * (∑ i ∈ s, y i ^ q) ^ (1 / q)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.holders_discrete_inequality_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms holders_discrete_inequality_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
