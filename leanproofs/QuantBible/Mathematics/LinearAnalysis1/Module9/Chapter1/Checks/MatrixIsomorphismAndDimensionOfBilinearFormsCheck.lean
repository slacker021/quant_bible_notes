import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.MatrixIsomorphismAndDimensionOfBilinearForms

/-!
# Audit File for: MatrixIsomorphismAndDimensionOfBilinearForms
# Markdown Proof: [[Proof of Matrix Isomorphism and Dimension of Bilinear Forms]]
# Purpose: Kernel-checked sanity checks and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity / Non-Degeneracy Check
/--
Demonstrates that for `n = 2`, the bilinear form space `ℝ^2` does not have
dimension equal to `dim V = 2`, confirming the quadratic exponent in
`dimension_of_bilinear_forms`.
-/
lemma dimension_not_linear_counterexample :
    Module.finrank ℝ (LinearMap.BilinForm ℝ (Fin 2 → ℝ)) ≠
      Module.finrank ℝ (Fin 2 → ℝ) := by
  rw [dimension_of_bilinear_forms, Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2))]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V] : True := by
  fail_if_success
    (have _ : Module.finrank F (LinearMap.BilinForm F V) ≠ (Module.finrank F V) ^ 2 := by
      aesop)
  fail_if_success
    (have _ : Module.finrank F (LinearMap.BilinForm F V) ≠ (Module.finrank F V) ^ 2 := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks.dimension_not_linear_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_not_linear_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks
