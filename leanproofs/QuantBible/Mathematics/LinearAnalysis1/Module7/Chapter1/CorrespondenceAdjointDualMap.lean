-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Proposition: Correspondence Between the Adjoint and the Dual Map
# Markdown Proof: [[Proof of Correspondence Between the Adjoint and the Dual Map]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 7A
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized over `RCLike 𝕜` to cover both `ℝ` and `ℂ` simultaneously. In Mathlib, the inner
  product `⟪x, y⟫_𝕜` is conjugate-linear in the first argument and linear in the second, so the
  Riesz functional `InnerProductSpace.toDual 𝕜 V u` acts via `v ↦ ⟪u, v⟫_𝕜`.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]`, `[CompleteSpace V]`, `[NormedAddCommGroup W]`,
  `[InnerProductSpace 𝕜 W]`, `[FiniteDimensional 𝕜 W]`, `[CompleteSpace W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open scoped InnerProductSpace

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- No novel domain definitions are required; canonical Mathlib objects are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
-- No auxiliary private helper lemmas are required for this proof.

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the intertwining identity between the dual map `T.dualMap` and the adjoint
`T.adjoint` under the Riesz identifications `InnerProductSpace.toDual`.
-/
theorem correspondence_adjoint_dual_map
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [CompleteSpace V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    [CompleteSpace W]
    (T : V →ₗ[𝕜] W)
    (w : W) :
    T.dualMap ((InnerProductSpace.toDual 𝕜 W w).toLinearMap) =
      (InnerProductSpace.toDual 𝕜 V (T.adjoint w)).toLinearMap := by
  ext v
  -- Milestone 1: Unfold the dual map and Riesz functional, then apply the adjoint identity.
  calc
    (T.dualMap ((InnerProductSpace.toDual 𝕜 W w).toLinearMap)) v
        = (InnerProductSpace.toDual 𝕜 W w) (T v) := rfl
    _ = ⟪w, T v⟫_𝕜 := InnerProductSpace.toDual_apply_apply
    _ = ⟪T.adjoint w, v⟫_𝕜 := (LinearMap.adjoint_inner_left T v w).symm
    _ = (InnerProductSpace.toDual 𝕜 V (T.adjoint w)) v :=
        (InnerProductSpace.toDual_apply_apply).symm
    _ = ((InnerProductSpace.toDual 𝕜 V (T.adjoint w)).toLinearMap) v := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the intertwining identity holds on the concrete nontrivial Euclidean spaces
`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)` with a nonzero linear map `T`
and a nonzero vector `w`.
-/
lemma correspondence_adjoint_dual_map_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (w : EuclideanSpace ℝ (Fin 1)),
      T ≠ 0 ∧
      w ≠ 0 ∧
      T.dualMap ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) w).toLinearMap) =
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (T.adjoint w)).toLinearMap := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun x => WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => 2 * x 0 - x 1)
      map_add' := by
        intro x y
        ext i
        simp
        ring
      map_smul' := by
        intro c x
        ext i
        simp
        ring }
  let w : EuclideanSpace ℝ (Fin 1) :=
    (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => 3)
  refine ⟨T, w, ?_, ?_, correspondence_adjoint_dual_map T w⟩
  · intro h_zero
    have h_eval := congr_arg
      (fun S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) =>
        S ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]) 0)
      h_zero
    norm_num [T] at h_eval
  · intro h_zero
    have h_eval := congr_arg (fun y : EuclideanSpace ℝ (Fin 1) => y 0) h_zero
    norm_num [w] at h_eval

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.correspondence_adjoint_dual_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms correspondence_adjoint_dual_map

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.correspondence_adjoint_dual_map_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms correspondence_adjoint_dual_map_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
