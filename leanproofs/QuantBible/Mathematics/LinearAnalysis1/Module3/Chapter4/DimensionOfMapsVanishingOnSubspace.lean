-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 4
# Target: Dimension of Linear Maps Vanishing on a Subspace
# Markdown Proof: [[Proof of Dimension of Linear Maps Vanishing on a Subspace]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The statement is formalized over an arbitrary field `F` rather than restricting
  to `ℝ` or `ℂ`, strictly generalizing the scalar field hypothesis.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[Module.Finite F V]`, `[AddCommGroup W]`, `[Module F W]`,
  `[Module.Finite F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

-- Zone 3: Supporting Definitions
/--
The subspace `E = {T ∈ L(V, W) : U ⊆ ker T}` of linear maps from `V` to `W`
that vanish on the subspace `U`.
This simultaneously establishes Proposition 1 (that `E` is a subspace of `V →ₗ[F] W`).
-/
def mapsVanishingOn
    (F : Type*) [Field F]
    (V : Type*) [AddCommGroup V] [Module F V]
    (W : Type*) [AddCommGroup W] [Module F W]
    (U : Submodule F V) : Submodule F (V →ₗ[F] W) where
  carrier := {T : V →ₗ[F] W | U ≤ LinearMap.ker T}
  zero_mem' := by
    intro u _
    simp
  add_mem' := by
    intro S T hS hT u hu
    change S u + T u = 0
    have hSu : S u = 0 := hS hu
    have hTu : T u = 0 := hT hu
    simp [hSu, hTu]
  smul_mem' := by
    intro c T hT u hu
    change c • T u = 0
    have hTu : T u = 0 := hT hu
    simp [hTu]

-- Zone 5: Primary Target Theorem
/--
Proposition 2: For finite-dimensional vector spaces `V` and `W` over a field `F`
and a subspace `U ≤ V`, the subspace `mapsVanishingOn F V W U` of linear maps
vanishing on `U` has dimension `(dim V - dim U) * dim W`.
-/
theorem dimension_of_maps_vanishing_on_subspace
    (F : Type*) [Field F]
    (V : Type*) [AddCommGroup V] [Module F V] [Module.Finite F V]
    (W : Type*) [AddCommGroup W] [Module F W] [Module.Finite F W]
    (U : Submodule F V) :
    Module.finrank F (mapsVanishingOn F V W U) =
      (Module.finrank F V - Module.finrank F U) * Module.finrank F W := by
  -- Define the restriction linear map Φ : (V →ₗ[F] W) →ₗ[F] (U →ₗ[F] W).
  let Φ : (V →ₗ[F] W) →ₗ[F] (U →ₗ[F] W) :=
    { toFun := fun T => T.domRestrict U
      map_add' := fun S T => by
        ext u
        rfl
      map_smul' := fun c T => by
        ext u
        rfl }
  -- Step 1: Identify `ker Φ = mapsVanishingOn F V W U`.
  have h_ker : LinearMap.ker Φ = mapsVanishingOn F V W U := by
    ext T
    constructor
    · intro hT u hu
      have h := congrArg (fun f : U →ₗ[F] W => f ⟨u, hu⟩) hT
      exact h
    · intro hT
      ext ⟨u, hu⟩
      exact hT hu
  -- Step 2: Identify `range Φ = ⊤` (surjectivity via complement projection).
  have h_surj : Function.Surjective Φ := by
    intro S
    obtain ⟨U', hU'⟩ := Submodule.exists_isCompl U
    refine ⟨S.comp (Submodule.projectionOnto U U' hU'), ?_⟩
    ext ⟨u, hu⟩
    change S (Submodule.projectionOnto U U' hU' u) = S ⟨u, hu⟩
    rw [Submodule.projectionOnto_apply_left hU' ⟨u, hu⟩]
  have h_range : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.mpr h_surj
  -- Step 3: Apply the Fundamental Theorem of Linear Maps (Rank-Nullity) to Φ.
  have h_rn := LinearMap.finrank_range_add_finrank_ker Φ
  rw [h_range, h_ker, finrank_top] at h_rn
  -- Step 4: Compute `finrank F (V →ₗ[F] W)` and `finrank F (U →ₗ[F] W)`.
  have h_dim_VW : Module.finrank F (V →ₗ[F] W) = Module.finrank F V * Module.finrank F W := by
    classical
    let e := LinearMap.toMatrix (Module.finBasis F V) (Module.finBasis F W)
    rw [e.finrank_eq, Module.finrank_matrix]
    simp [Nat.mul_comm]
  have h_dim_UW : Module.finrank F (U →ₗ[F] W) = Module.finrank F U * Module.finrank F W := by
    classical
    let e := LinearMap.toMatrix (Module.finBasis F U) (Module.finBasis F W)
    rw [e.finrank_eq, Module.finrank_matrix]
    simp [Nat.mul_comm]
  rw [h_dim_UW, h_dim_VW] at h_rn
  rw [Nat.sub_mul]
  omega

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem is instantiated by the non-degenerate witness
`V = ℝ²`, `W = ℝ²`, and `U = span {(1, 0)}`, where `dim E = (2 - 1) * 2 = 2`.
-/
lemma dimension_of_maps_vanishing_on_subspace_witness :
    Module.finrank ℝ
      (mapsVanishingOn ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
        (Submodule.span ℝ {![1, 0]})) = 2 := by
  have h := dimension_of_maps_vanishing_on_subspace ℝ (Fin 2 → ℝ) (Fin 2 → ℝ)
    (Submodule.span ℝ {![1, 0]})
  have h_ne : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
    intro h0
    have := congrFun h0 0
    norm_num at this
  have h_dim_U : Module.finrank ℝ (Submodule.span ℝ {![1, 0]} : Submodule ℝ (Fin 2 → ℝ)) = 1 :=
    finrank_span_singleton h_ne
  rw [h, h_dim_U]
  simp

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.dimension_of_maps_vanishing_on_subspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_maps_vanishing_on_subspace

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.dimension_of_maps_vanishing_on_subspace_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_maps_vanishing_on_subspace_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
