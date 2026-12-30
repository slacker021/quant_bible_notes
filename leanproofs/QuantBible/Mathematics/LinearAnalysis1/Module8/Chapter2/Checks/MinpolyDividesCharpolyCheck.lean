import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.MinpolyDividesCharpoly

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.MinpolyDividesCharpoly
# Markdown Proof:
  [[Proof of Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nontriviality premise on the vector space: on the zero space `Unit`,
-- `Module.finrank ℂ Unit = 0`, so the operator admits no eigenvalues and
-- `minpoly ℂ T = 1 = T.charpoly` has degree `0` rather than `≥ 1`.
/--
Demonstrates that removing the nontriviality premise admits the zero-dimensional
vector space `Unit`, where the characteristic polynomial has degree `0` and has
no zeros in `ℂ`.
-/
lemma minpoly_divides_charpoly_sensitivity_counterexample :
    ∃ (T : Module.End ℂ Unit),
      T.charpoly.natDegree = 0 ∧
      ¬ (∃ μ : ℂ, T.charpoly.IsRoot μ) := by
  let T : Module.End ℂ Unit := 0
  have h_deg : T.charpoly.natDegree = 0 := by
    rw [LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  have h_no_root : ¬ (∃ μ : ℂ, T.charpoly.IsRoot μ) := by
    rintro ⟨μ, hμ⟩
    have h_const : T.charpoly = 1 := by
      have h_monic : T.charpoly.Monic := T.charpoly_monic
      exact Polynomial.eq_one_of_monic_natDegree_zero h_monic h_deg
    rw [h_const, Polynomial.IsRoot.def, Polynomial.eval_one] at hμ
    exact one_ne_zero hμ
  exact ⟨T, h_deg, h_no_root⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    [Nontrivial V]
    (T : Module.End ℂ V) : True := by
  fail_if_success
    (have _ : ¬ (minpoly ℂ T ∣ T.charpoly) := by aesop)
  fail_if_success
    (have _ : ¬ ((minpoly ℂ T).natDegree ≤ T.charpoly.natDegree) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks.minpoly_divides_charpoly_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minpoly_divides_charpoly_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks
