-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Theorem: Dimension of the Tensor Product of Two Vector Spaces
# Markdown Proof:
  [[Proof of Dimension of the Tensor Product of Two Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Following Axler's definition in the Markdown proof,
  the tensor product `V ⊗ W` is the vector space `ℬ(V', W')` of bilinear functionals
  `Module.Dual F V →ₗ[F] Module.Dual F W →ₗ[F] F`. For finite-dimensional vector spaces
  `V` and `W` over a field `F`, `finrank F V' = finrank F V` and `finrank F W' = finrank F W`,
  yielding `finrank F ℬ(V', W') = finrank F V' * finrank F W' = finrank F V * finrank F W`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

-- Zone 3: Main Theorem

/--
For finite-dimensional vector spaces `V` and `W` over a field `F`,
the dimension of the tensor product `V ⊗ W := ℬ(V', W')` equals
`(dim V) * (dim W)`.
-/
theorem dimension_of_tensor_product
    {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W] :
    Module.finrank F (Module.Dual F V →ₗ[F] Module.Dual F W →ₗ[F] F) =
      Module.finrank F V * Module.finrank F W := by
  have hV : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
    Subspace.dual_finrank_eq
  have hW : Module.finrank F (Module.Dual F W) = Module.finrank F W :=
    Subspace.dual_finrank_eq
  rw [Module.finrank_linearMap, hV, Module.finrank_linearMap, hW, Module.finrank_self, mul_one]

-- Zone 4: Explicit Non-Vacuity Witness
/--
Explicit non-vacuity witness with `V = ℝ²` and `W = ℝ³`:
`dim (ℝ²)' = 2`, `dim (ℝ³)' = 3`, and `dim ℬ((ℝ²)', (ℝ³)') = 2 * 3 = 6`.
-/
theorem dimension_of_tensor_product_witness :
    Module.finrank ℝ (Module.Dual ℝ (Fin 2 → ℝ)) = 2 ∧
      Module.finrank ℝ (Module.Dual ℝ (Fin 3 → ℝ)) = 3 ∧
      Module.finrank ℝ
        (Module.Dual ℝ (Fin 2 → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin 3 → ℝ) →ₗ[ℝ] ℝ) = 6 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  · rw [Subspace.dual_finrank_eq, Module.finrank_fin_fun]
  · rw [dimension_of_tensor_product, Module.finrank_fin_fun, Module.finrank_fin_fun]

-- Zone 5: Axiom Footprint Verification
/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.dimension_of_tensor_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dimension_of_tensor_product

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.dimension_of_tensor_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dimension_of_tensor_product_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
