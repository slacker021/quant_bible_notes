import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.DimensionOfBilinearFunctionals

/-!
# Audit File for: DimensionOfBilinearFunctionals
# Markdown Proof: [[Proof of Dimension of the Vector Space of Bilinear Functionals]]
# Purpose: Kernel-checked sanity checks and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity / Non-Degeneracy Check
/--
Demonstrates that for `V = ℝ^2` and `W = ℝ^3`, the space of bilinear functionals
does not have dimension equal to `dim V + dim W = 5`, confirming the product
formula in `dimension_of_bilinear_functionals`.
-/
lemma dimension_not_additive_counterexample :
    Module.finrank ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ≠
      Module.finrank ℝ (Fin 2 → ℝ) + Module.finrank ℝ (Fin 3 → ℝ) := by
  rw [dimension_of_bilinear_functionals,
    Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2)),
    Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 3))]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V W : Type*}
    [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] : True := by
  fail_if_success
    (have _ : Module.finrank F (V →ₗ[F] W →ₗ[F] F) ≠
        Module.finrank F V * Module.finrank F W := by aesop)
  fail_if_success
    (have _ : Module.finrank F (V →ₗ[F] W →ₗ[F] F) ≠
        Module.finrank F V * Module.finrank F W := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.Checks.dimension_not_additive_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_not_additive_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.Checks
