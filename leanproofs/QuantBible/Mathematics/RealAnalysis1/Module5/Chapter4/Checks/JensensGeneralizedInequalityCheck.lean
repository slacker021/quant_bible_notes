import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.JensensGeneralizedInequality

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.JensensGeneralizedInequality
# Markdown Proof: [[Proof of Jensen's Generalized Convex Inequality]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `ConvexOn ℝ s f` premise (taking the concave function `f(x) = -x ^ 2` on `Set.Ioo 0 3`)
-- and exhibits strictly positive weights summing to 1 for which Jensen's inequality fails strictly.
/--
Demonstrates that removing `ConvexOn ℝ s f` from `jensens_generalized_inequality` admits
a smooth function on an open interval with positive weights summing to `1` that strictly
violates Jensen's inequality.
-/
lemma jensens_generalized_inequality_sensitivity_counterexample :
    ∃ (s : Set ℝ) (f : ℝ → ℝ) (t : Finset (Fin 2)) (w x : Fin 2 → ℝ),
      (∀ i ∈ t, 0 < w i) ∧
      ∑ i ∈ t, w i = 1 ∧
      (∀ i ∈ t, x i ∈ s) ∧
      ∑ i ∈ t, w i * f (x i) < f (∑ i ∈ t, w i * x i) := by
  refine ⟨Set.Ioo (0 : ℝ) 3, fun y => -(y ^ 2), Finset.univ, ![1 / 2, 1 / 2], ![1, 2],
    ?_, ?_, ?_, ?_⟩
  · intro i _
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · intro i _
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {ι : Type*}
    {s : Set ℝ}
    {f : ℝ → ℝ}
    (hf : ConvexOn ℝ s f)
    (t : Finset ι)
    (w x : ι → ℝ)
    (hw_nonneg : ∀ i ∈ t, 0 ≤ w i)
    (hw_sum : ∑ i ∈ t, w i = 1)
    (hx_mem : ∀ i ∈ t, x i ∈ s) : True := by
  have _ : ConvexOn ℝ s f ∧ (∀ i ∈ t, 0 ≤ w i) ∧ (∑ i ∈ t, w i = 1) ∧ (∀ i ∈ t, x i ∈ s) :=
    ⟨hf, hw_nonneg, hw_sum, hx_mem⟩
  fail_if_success
    (have _ : ¬ (f (∑ i ∈ t, w i * x i) ≤ ∑ i ∈ t, w i * f (x i)) := by
      aesop)
  fail_if_success
    (have _ : ¬ (f (∑ i ∈ t, w i * x i) ≤ ∑ i ∈ t, w i * f (x i)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.jensens_generalized_inequality_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jensens_generalized_inequality_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
