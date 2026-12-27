import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.DimensionalClassificationFinDim

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4
# Target: Audit and Sensitivity Checks for Dimensional Classification
# Markdown Proof: [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

/--
Sensitivity counterexample: finite-dimensional spaces of different dimensions (`Fin 1 → ℝ`
and `Fin 2 → ℝ`) are not linearly isomorphic.
-/
theorem different_finrank_not_equiv :
    ¬ Nonempty ((Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ)) := by
  intro h_equiv
  have h_eq : Module.finrank ℝ (Fin 1 → ℝ) = Module.finrank ℝ (Fin 2 → ℝ) :=
    dimensional_classification_fin_dim.mp h_equiv
  simp at h_eq

/--
Lightweight poison-pill smoke test verifying that standard automation cannot refute the
dimensional classification equivalence.
-/
example (F : Type*) [Field F]
    (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W : Type*) [AddCommGroup W] [Module F W] [Module.Finite F W] :
    Nonempty (V ≃ₗ[F] W) ↔ Module.finrank F V = Module.finrank F W := by
  fail_if_success
    exfalso
    exact (by linarith : False)
  exact dimensional_classification_fin_dim

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.different_finrank_not_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms different_finrank_not_equiv

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
