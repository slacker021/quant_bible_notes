-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 4
# Target: Theorem: Dimension of the Space of Linear Maps
# Markdown Proof: [[Proof of Dimension of the Space of Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Theorem 3.61 (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The statement is formalized over an arbitrary field `F` rather than restricting
  to `ℝ` or `ℂ`, strictly generalizing the scalar field hypothesis.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[AddCommGroup W]`, `[Module F W]`, `[Module.Finite F V]`,
  `[Module.Finite F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for finite-dimensional vector spaces `V` and `W` over a field `F`,
the space of linear maps `V →ₗ[F] W` is finite-dimensional and its dimension equals
the product of the dimensions of `V` and `W`.
-/
theorem dimension_of_space_of_linear_maps
    (F : Type*) [Field F]
    (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W : Type*) [AddCommGroup W] [Module F W] [Module.Finite F W] :
    Module.Finite F (V →ₗ[F] W) ∧
      Module.finrank F (V →ₗ[F] W) = Module.finrank F V * Module.finrank F W := by
  -- Milestone 1: Establish finite-dimensionality of `V →ₗ[F] W` via bases or matrix isomorphism.
  have h_fin : Module.Finite F (V →ₗ[F] W) := inferInstance
  -- Milestone 2: Compute `finrank F (V →ₗ[F] W)` via the matrix-representation isomorphism.
  have h_dim : Module.finrank F (V →ₗ[F] W) = Module.finrank F V * Module.finrank F W := by
    classical
    let bV := Module.finBasis F V
    let bW := Module.finBasis F W
    let e : (V →ₗ[F] W) ≃ₗ[F]
        Matrix (Fin (Module.finrank F W)) (Fin (Module.finrank F V)) F :=
      LinearMap.toMatrix bV bW
    calc
      Module.finrank F (V →ₗ[F] W)
          = Module.finrank F (Matrix (Fin (Module.finrank F W)) (Fin (Module.finrank F V)) F) :=
            e.finrank_eq
      _ = Fintype.card (Fin (Module.finrank F W)) *
            Fintype.card (Fin (Module.finrank F V)) * Module.finrank F F :=
            Module.finrank_matrix F F (Fin (Module.finrank F W)) (Fin (Module.finrank F V))
      _ = Module.finrank F W * Module.finrank F V := by simp
      _ = Module.finrank F V * Module.finrank F W := Nat.mul_comm _ _
  exact ⟨h_fin, h_dim⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem is instantiated by the non-degenerate witness `V = ℝ²`
and `W = ℝ³`, where `dim L(ℝ², ℝ³) = 2 * 3 = 6`.
-/
lemma dimension_of_space_of_linear_maps_witness :
    Module.Finite ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) ∧
      Module.finrank ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = 6 := by
  have h := dimension_of_space_of_linear_maps ℝ (Fin 2 → ℝ) (Fin 3 → ℝ)
  refine ⟨h.1, ?_⟩
  calc
    Module.finrank ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))
        = Module.finrank ℝ (Fin 2 → ℝ) * Module.finrank ℝ (Fin 3 → ℝ) := h.2
    _ = 2 * 3 := by simp
    _ = 6 := by norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.dimension_of_space_of_linear_maps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_space_of_linear_maps

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.dimension_of_space_of_linear_maps_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_space_of_linear_maps_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
