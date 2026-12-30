-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Data.List.TFAE

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Characterization of Orthogonal Projections via Self-Adjoint and Normal Idempotents
# Markdown Proof: [[Proof of Characterization of Orthogonal Projections via Self-Adjoint and Normal Idempotents]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 7A (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over any
  `RCLike 𝕜` (covering both `ℝ` and `ℂ`). Additional Lean-only technical typeclasses:
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas

/--
Verifies that a normal operator maps every vector orthogonal to its range to zero.
-/
private lemma normal_apply_eq_zero_of_mem_range_orthogonal
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (P : V →ₗ[𝕜] V)
    (h_normal : P.comp (LinearMap.adjoint P) = (LinearMap.adjoint P).comp P)
    {w : V}
    (hw : w ∈ (LinearMap.range P)ᗮ) :
    P w = 0 := by
  have h_adj_zero : LinearMap.adjoint P w = 0 := by
    apply ext_inner_left 𝕜
    intro x
    calc
      ⟪x, LinearMap.adjoint P w⟫_𝕜 = ⟪P x, w⟫_𝕜 := LinearMap.adjoint_inner_right P x w
      _ = 0 := hw (P x) ⟨x, rfl⟩
      _ = ⟪x, 0⟫_𝕜 := (inner_zero_right x).symm
  have h_inner_zero : ⟪P w, P w⟫_𝕜 = 0 := by
    calc
      ⟪P w, P w⟫_𝕜 = ⟪w, (LinearMap.adjoint P).comp P w⟫_𝕜 :=
        (LinearMap.adjoint_inner_right P w (P w)).symm
      _ = ⟪w, P.comp (LinearMap.adjoint P) w⟫_𝕜 := by rw [← h_normal]
      _ = ⟪w, P (LinearMap.adjoint P w)⟫_𝕜 := rfl
      _ = ⟪w, P 0⟫_𝕜 := by rw [h_adj_zero]
      _ = ⟪w, 0⟫_𝕜 := by rw [map_zero]
      _ = 0 := inner_zero_right w
  exact inner_self_eq_zero.mp h_inner_zero

-- Zone 5: Primary Target Theorem

/--
For an idempotent linear operator `P` on a nonzero finite-dimensional inner product space `V`
over `ℝ` or `ℂ`, the following statements are equivalent:
1. `P` is self-adjoint (`LinearMap.adjoint P = P`).
2. `P` is normal (`P.comp (LinearMap.adjoint P) = (LinearMap.adjoint P).comp P`).
3. There exists a subspace `U` of `V` such that `P` agrees with the orthogonal projection onto `U`.
-/
theorem characterization_of_orthogonal_projections_via_self_adjoint_and_normal_idempotents
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [Nontrivial V]
    (P : V →ₗ[𝕜] V)
    (h_idem : P.comp P = P) :
    List.TFAE
      [ LinearMap.adjoint P = P
      , P.comp (LinearMap.adjoint P) = (LinearMap.adjoint P).comp P
      , ∃ U : Submodule 𝕜 V, ∀ v : V, P v = (U.orthogonalProjectionOnto v : V)
      ] := by
  tfae_have 1 → 2 := by
    intro h_sa
    calc
      P.comp (LinearMap.adjoint P) = P.comp P := by rw [h_sa]
      _ = (LinearMap.adjoint P).comp P := by rw [h_sa]
  tfae_have 2 → 3 := by
    intro h_normal
    let U : Submodule 𝕜 V := LinearMap.range P
    refine ⟨U, fun v => ?_⟩
    let u : V := (U.orthogonalProjectionOnto v : V)
    let w : V := v - u
    have hu_mem : u ∈ U := (U.orthogonalProjectionOnto v).property
    have hw_mem : w ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v
    -- Milestone 1: Since `u` lies in the range of `P`, idempotence yields `P u = u`.
    have h_Pu : P u = u := by
      rcases hu_mem with ⟨x, hx⟩
      calc
        P u = P (P x) := by rw [← hx]
        _ = P.comp P x := rfl
        _ = P x := by rw [h_idem]
        _ = u := hx
    -- Milestone 2: Since `w` is orthogonal to the range of `P`, normality yields `P w = 0`.
    have h_Pw : P w = 0 :=
      normal_apply_eq_zero_of_mem_range_orthogonal P h_normal hw_mem
    -- Milestone 3: Recombine `v = u + w` by linearity.
    calc
      P v = P (u + w) := by simp [w]
      _ = P u + P w := map_add P u w
      _ = u + 0 := by rw [h_Pu, h_Pw]
      _ = u := add_zero u
      _ = (U.orthogonalProjectionOnto v : V) := rfl
  tfae_have 3 → 1 := by
    rintro ⟨U, h_proj⟩
    apply LinearMap.ext
    intro v₂
    apply ext_inner_left 𝕜
    intro v₁
    let u₁ : V := (U.orthogonalProjectionOnto v₁ : V)
    let w₁ : V := v₁ - u₁
    let u₂ : V := (U.orthogonalProjectionOnto v₂ : V)
    let w₂ : V := v₂ - u₂
    have hu₁_mem : u₁ ∈ U := (U.orthogonalProjectionOnto v₁).property
    have hw₁_mem : w₁ ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v₁
    have hu₂_mem : u₂ ∈ U := (U.orthogonalProjectionOnto v₂).property
    have hw₂_mem : w₂ ∈ Uᗮ := Submodule.sub_starProjection_mem_orthogonal v₂
    have h_u₁_w₂ : ⟪u₁, w₂⟫_𝕜 = 0 := hw₂_mem u₁ hu₁_mem
    have h_w₁_u₂ : ⟪w₁, u₂⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, hw₁_mem u₂ hu₂_mem, map_zero]
    -- Milestone 1: Expand `⟪P v₁, v₂⟫` using orthogonality.
    have h_lhs : ⟪P v₁, v₂⟫_𝕜 = ⟪u₁, u₂⟫_𝕜 := by
      calc
        ⟪P v₁, v₂⟫_𝕜 = ⟪u₁, u₂ + w₂⟫_𝕜 := by rw [h_proj v₁]; simp [u₁, u₂, w₂]
        _ = ⟪u₁, u₂⟫_𝕜 + ⟪u₁, w₂⟫_𝕜 := inner_add_right u₁ u₂ w₂
        _ = ⟪u₁, u₂⟫_𝕜 + 0 := by rw [h_u₁_w₂]
        _ = ⟪u₁, u₂⟫_𝕜 := add_zero _
    -- Milestone 2: Expand `⟪v₁, P v₂⟫` using orthogonality.
    have h_rhs : ⟪v₁, P v₂⟫_𝕜 = ⟪u₁, u₂⟫_𝕜 := by
      calc
        ⟪v₁, P v₂⟫_𝕜 = ⟪u₁ + w₁, u₂⟫_𝕜 := by rw [h_proj v₂]; simp [u₁, w₁, u₂]
        _ = ⟪u₁, u₂⟫_𝕜 + ⟪w₁, u₂⟫_𝕜 := inner_add_left u₁ w₁ u₂
        _ = ⟪u₁, u₂⟫_𝕜 + 0 := by rw [h_w₁_u₂]
        _ = ⟪u₁, u₂⟫_𝕜 := add_zero _
    calc
      ⟪v₁, LinearMap.adjoint P v₂⟫_𝕜 = ⟪P v₁, v₂⟫_𝕜 :=
        LinearMap.adjoint_inner_right P v₁ v₂
      _ = ⟪u₁, u₂⟫_𝕜 := h_lhs
      _ = ⟪v₁, P v₂⟫_𝕜 := h_rhs.symm
  tfae_finish

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all hypotheses of
`characterization_of_orthogonal_projections_via_self_adjoint_and_normal_idempotents`
are jointly satisfiable on `EuclideanSpace ℝ (Fin 2)` by a non-trivial orthogonal projection
that is neither zero nor the identity.
-/
lemma characterization_of_orthogonal_projections_witness :
    ∃ (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      P.comp P = P ∧
      P ≠ 0 ∧
      P ≠ LinearMap.id := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    U.subtype.comp U.orthogonalProjectionOnto.toLinearMap
  have h_e₀_mem : e₀ ∈ U := Submodule.subset_span (Set.mem_singleton e₀)
  have h_e₁_orth : e₁ ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
    rw [inner_smul_left]
    have h_orth : ⟪e₀, e₁⟫_ℝ = 0 := by
      simp [e₀, e₁, EuclideanSpace.inner_single_left]
    simp [h_orth]
  have h_P_e₀ : P e₀ = e₀ := by
    change (U.orthogonalProjectionOnto e₀ : EuclideanSpace ℝ (Fin 2)) = e₀
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨e₀, h_e₀_mem⟩)
  have h_P_e₁ : P e₁ = 0 := by
    change (U.orthogonalProjectionOnto e₁ : EuclideanSpace ℝ (Fin 2)) = 0
    exact congrArg Subtype.val (Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal h_e₁_orth)
  refine ⟨P, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro v
    change (U.orthogonalProjectionOnto (U.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2)) = (U.orthogonalProjectionOnto v : EuclideanSpace ℝ (Fin 2))
    exact congrArg Subtype.val
      (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (U.orthogonalProjectionOnto v))
  · intro h_zero
    have h_eq : P e₀ = 0 := by rw [h_zero]; rfl
    rw [h_P_e₀] at h_eq
    have h_one : (e₀ : EuclideanSpace ℝ (Fin 2)) 0 = 0 := congrArg (fun x => x 0) h_eq
    simp [e₀] at h_one
  · intro h_id
    have h_eq : P e₁ = e₁ := by rw [h_id]; rfl
    rw [h_P_e₁] at h_eq
    have h_one : (e₁ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := congrArg (fun x => x 1) h_eq.symm
    simp [e₁] at h_one

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.characterization_of_orthogonal_projections_via_self_adjoint_and_normal_idempotents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_of_orthogonal_projections_via_self_adjoint_and_normal_idempotents

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.characterization_of_orthogonal_projections_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_of_orthogonal_projections_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
