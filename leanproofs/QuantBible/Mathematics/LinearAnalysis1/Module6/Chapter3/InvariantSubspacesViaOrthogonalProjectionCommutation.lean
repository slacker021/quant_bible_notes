import Mathlib

/-!
# Invariant Subspaces via Orthogonal Projection Commutation

Formalization of the proof in:
`src/Mathematics/Linear Analysis 1/Module 6 - Inner Product Spaces/Proofs and Derivations/`
`Chapter 3/Proof of Invariant Subspaces via Orthogonal Projection Commutation.md`

Let `𝕜` be `ℝ` or `ℂ` (`[RCLike 𝕜]`), `V` an inner product space over `𝕜`,
`T : V →ₗ[𝕜] V` a linear operator, and `U : Submodule 𝕜 V` a finite-dimensional subspace
so that the orthogonal projection `P_U := U.starProjection.toLinearMap : V →ₗ[𝕜] V` is
well-defined.

* **Part 1** (`V` arbitrary inner product space):
  `U` is `T`-invariant iff `P_U ∘ₗ T ∘ₗ P_U = T ∘ₗ P_U`.
* **Part 2** (`V` finite-dimensional inner product space):
  Both `U` and `Uᗮ` are `T`-invariant iff `P_U ∘ₗ T = T ∘ₗ P_U`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.InvariantSubspacesViaOrthogonalProjectionCommutation

open Submodule

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- The orthogonal projection `P_U : V →ₗ[𝕜] V` as a linear map. -/
noncomputable def projLin (U : Submodule 𝕜 V) [U.HasOrthogonalProjection] : V →ₗ[𝕜] V :=
  (U.starProjection).toLinearMap

lemma projLin_apply_mem (U : Submodule 𝕜 V) [U.HasOrthogonalProjection] (v : V) :
    projLin U v ∈ U := by
  exact U.starProjection_apply_mem v

lemma projLin_eq_self_iff (U : Submodule 𝕜 V) [U.HasOrthogonalProjection] (v : V) :
    projLin U v = v ↔ v ∈ U := by
  exact U.starProjection_eq_self_iff

lemma projLin_eq_zero_iff (U : Submodule 𝕜 V) [U.HasOrthogonalProjection] (v : V) :
    projLin U v = 0 ↔ v ∈ Uᗮ := by
  exact U.starProjection_apply_eq_zero_iff

end Helpers

section Part1

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- **Part 1 Boundary Case (`U = ⊥`)**: The zero subspace is always `T`-invariant,
and `P_⊥ = 0` so `P_⊥ ∘ₗ T ∘ₗ P_⊥ = T ∘ₗ P_⊥`. -/
theorem part1_boundary_bot (T : V →ₗ[𝕜] V) :
    (∀ u ∈ (⊥ : Submodule 𝕜 V), T u ∈ (⊥ : Submodule 𝕜 V)) ∧
      projLin (⊥ : Submodule 𝕜 V) ∘ₗ T ∘ₗ projLin (⊥ : Submodule 𝕜 V) =
        T ∘ₗ projLin (⊥ : Submodule 𝕜 V) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    rw [Submodule.mem_bot] at hu ⊢
    rw [hu, map_zero]
  · ext v
    have h0 : projLin (⊥ : Submodule 𝕜 V) v = 0 := by
      rw [projLin_eq_zero_iff, Submodule.bot_orthogonal_eq_top]
      exact Submodule.mem_top
    simp [LinearMap.comp_apply, h0, map_zero]

/-- **Part 1 Forward Direction**: If `U` is `T`-invariant, then
`P_U ∘ₗ T ∘ₗ P_U = T ∘ₗ P_U`. -/
theorem part1_forward (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] (T : V →ₗ[𝕜] V)
    (hU : ∀ u ∈ U, T u ∈ U) :
    projLin U ∘ₗ T ∘ₗ projLin U = T ∘ₗ projLin U := by
  ext v
  simp only [LinearMap.comp_apply]
  have hmem : T (projLin U v) ∈ U := hU _ (projLin_apply_mem U v)
  exact (projLin_eq_self_iff U _).mpr hmem

/-- **Part 1 Converse Direction**: If `P_U ∘ₗ T ∘ₗ P_U = T ∘ₗ P_U`, then `U` is
`T`-invariant. -/
theorem part1_converse (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U] (T : V →ₗ[𝕜] V)
    (hcomm : projLin U ∘ₗ T ∘ₗ projLin U = T ∘ₗ projLin U) :
    ∀ u ∈ U, T u ∈ U := by
  intro u hu
  have hPu : projLin U u = u := (projLin_eq_self_iff U u).mpr hu
  have heq := LinearMap.congr_fun hcomm u
  simp only [LinearMap.comp_apply, hPu] at heq
  rw [← heq]
  exact projLin_apply_mem U (T u)

/-- **Part 1 (Invariance of `U` and Idempotent Commutation)**:
For any finite-dimensional subspace `U` of an arbitrary inner product space `V`
and any linear operator `T : V →ₗ[𝕜] V`,
`U` is `T`-invariant iff `P_U ∘ₗ T ∘ₗ P_U = T ∘ₗ P_U`. -/
theorem invariant_iff_idempotent_comm (U : Submodule 𝕜 V) [FiniteDimensional 𝕜 U]
    (T : V →ₗ[𝕜] V) :
    (∀ u ∈ U, T u ∈ U) ↔ projLin U ∘ₗ T ∘ₗ projLin U = T ∘ₗ projLin U :=
  ⟨part1_forward U T, part1_converse U T⟩

end Part1

section Part2

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **Part 2 Boundary Case (`dim V = 0`)**: Both `U` and `Uᗮ` are `T`-invariant, and
`P_U ∘ₗ T = T ∘ₗ P_U`. -/
theorem part2_boundary_finrank_zero (h0 : Module.finrank 𝕜 V = 0)
    (U : Submodule 𝕜 V) (T : V →ₗ[𝕜] V) :
    ((∀ u ∈ U, T u ∈ U) ∧ (∀ w ∈ Uᗮ, T w ∈ Uᗮ)) ∧
      projLin U ∘ₗ T = T ∘ₗ projLin U := by
  have : Subsingleton V := Module.finrank_zero_iff.mp h0
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u _
    have hu0 : T u = 0 := Subsingleton.elim _ _
    rw [hu0]
    exact U.zero_mem
  · intro w _
    have hw0 : T w = 0 := Subsingleton.elim _ _
    rw [hw0]
    exact Uᗮ.zero_mem
  · ext v
    exact Subsingleton.elim _ _

/-- **Part 2 Forward Direction**: If both `U` and `Uᗮ` are `T`-invariant, then
`P_U ∘ₗ T = T ∘ₗ P_U`. -/
theorem part2_forward (U : Submodule 𝕜 V) (T : V →ₗ[𝕜] V)
    (hU : ∀ u ∈ U, T u ∈ U) (hUperp : ∀ w ∈ Uᗮ, T w ∈ Uᗮ) :
    projLin U ∘ₗ T = T ∘ₗ projLin U := by
  ext v
  have hmem_sup : v ∈ U ⊔ Uᗮ := by
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := U)]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp hmem_sup with ⟨u, hu, w, hw, rfl⟩
  have hPTu : projLin U (T u) = T u := (projLin_eq_self_iff U _).mpr (hU u hu)
  have hPTw : projLin U (T w) = 0 := (projLin_eq_zero_iff U _).mpr (hUperp w hw)
  have hPu : projLin U u = u := (projLin_eq_self_iff U u).mpr hu
  have hPw : projLin U w = 0 := (projLin_eq_zero_iff U w).mpr hw
  simp only [LinearMap.comp_apply, map_add, hPTu, hPTw, hPu, hPw, add_zero, map_zero]

/-- **Part 2 Converse Direction**: If `P_U ∘ₗ T = T ∘ₗ P_U`, then both `U` and `Uᗮ`
are `T`-invariant. -/
theorem part2_converse (U : Submodule 𝕜 V) (T : V →ₗ[𝕜] V)
    (hcomm : projLin U ∘ₗ T = T ∘ₗ projLin U) :
    (∀ u ∈ U, T u ∈ U) ∧ (∀ w ∈ Uᗮ, T w ∈ Uᗮ) := by
  refine ⟨?_, ?_⟩
  · intro u hu
    have hPu : projLin U u = u := (projLin_eq_self_iff U u).mpr hu
    have heq := LinearMap.congr_fun hcomm u
    simp only [LinearMap.comp_apply, hPu] at heq
    rw [← heq]
    exact projLin_apply_mem U (T u)
  · intro w hw
    have hPw : projLin U w = 0 := (projLin_eq_zero_iff U w).mpr hw
    have heq := LinearMap.congr_fun hcomm w
    simp only [LinearMap.comp_apply, hPw, map_zero] at heq
    exact (projLin_eq_zero_iff U (T w)).mp heq

/-- **Part 2 (Joint Invariance of `U` and `Uᗮ` and Commutation)**:
For any subspace `U` of a finite-dimensional inner product space `V` and any linear
operator `T : V →ₗ[𝕜] V`, both `U` and `Uᗮ` are `T`-invariant iff
`P_U ∘ₗ T = T ∘ₗ P_U`. -/
theorem joint_invariant_iff_comm (U : Submodule 𝕜 V) (T : V →ₗ[𝕜] V) :
    ((∀ u ∈ U, T u ∈ U) ∧ (∀ w ∈ Uᗮ, T w ∈ Uᗮ)) ↔
      projLin U ∘ₗ T = T ∘ₗ projLin U :=
  ⟨fun h => part2_forward U T h.1 h.2, part2_converse U T⟩

end Part2

section NonVacuity

/-- **Non-Vacuity Witness**: On `V = EuclideanSpace ℝ (Fin 2)` with `T(x₀, x₁) = (2x₀, 3x₁)`
and `U = span {(1, 0)}`, we have `U ≠ ⊥`, both `U` and `Uᗮ` are `T`-invariant, and both
`P_U ∘ₗ T ∘ₗ P_U = T ∘ₗ P_U` and `P_U ∘ₗ T = T ∘ₗ P_U` hold simultaneously. -/
theorem non_vacuity_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let e0 : V := EuclideanSpace.single 0 (1 : ℝ)
    let U : Submodule ℝ V := Submodule.span ℝ {e0}
    let T : V →ₗ[ℝ] V :=
      { toFun := fun x =>
          WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (2 : ℝ) * x 0 else (3 : ℝ) * x 1)
        map_add' := fun x y => by
          ext i
          fin_cases i
          · change (2 : ℝ) * (x.ofLp 0 + y.ofLp 0) = (2 : ℝ) * x.ofLp 0 + (2 : ℝ) * y.ofLp 0
            ring
          · change (3 : ℝ) * (x.ofLp 1 + y.ofLp 1) = (3 : ℝ) * x.ofLp 1 + (3 : ℝ) * y.ofLp 1
            ring
        map_smul' := fun r x => by
          ext i
          fin_cases i
          · change (2 : ℝ) * (r * x.ofLp 0) = r * ((2 : ℝ) * x.ofLp 0)
            ring
          · change (3 : ℝ) * (r * x.ofLp 1) = r * ((3 : ℝ) * x.ofLp 1)
            ring }
    U ≠ ⊥ ∧
      (∀ u ∈ U, T u ∈ U) ∧
      (∀ w ∈ Uᗮ, T w ∈ Uᗮ) ∧
      projLin U ∘ₗ T ∘ₗ projLin U = T ∘ₗ projLin U ∧
      projLin U ∘ₗ T = T ∘ₗ projLin U := by
  intro V e0 U T
  have he0_ne : e0 ≠ 0 := by
    intro h
    have h0 := congr_arg (fun x : V => x 0) h
    simp [e0] at h0
  have hU_ne : U ≠ ⊥ := by
    intro h
    have hmem : e0 ∈ U := Submodule.subset_span (Set.mem_singleton e0)
    rw [h, Submodule.mem_bot] at hmem
    exact he0_ne hmem
  have hU_inv : ∀ u ∈ U, T u ∈ U := by
    intro u hu
    rw [Submodule.mem_span_singleton] at hu ⊢
    rcases hu with ⟨c, rfl⟩
    refine ⟨2 * c, ?_⟩
    ext i
    fin_cases i
    · change (2 * c) * (e0.ofLp 0) = (2 : ℝ) * (c * e0.ofLp 0)
      ring
    · change (2 * c) * (e0.ofLp 1) = (3 : ℝ) * (c * e0.ofLp 1)
      have he0_1 : e0.ofLp 1 = 0 := by simp [e0, EuclideanSpace.single]
      simp [he0_1]
  have hUperp_inv : ∀ w ∈ Uᗮ, T w ∈ Uᗮ := by
    intro w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hw ⊢
    have hw0 : w.ofLp 0 = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two] at hw
      simpa [e0, EuclideanSpace.single] using hw
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [T, e0, EuclideanSpace.single, hw0]
  have hpart1 : projLin U ∘ₗ T ∘ₗ projLin U = T ∘ₗ projLin U :=
    (invariant_iff_idempotent_comm U T).mp hU_inv
  have hpart2 : projLin U ∘ₗ T = T ∘ₗ projLin U :=
    (joint_invariant_iff_comm U T).mp ⟨hU_inv, hUperp_inv⟩
  exact ⟨hU_ne, hU_inv, hUperp_inv, hpart1, hpart2⟩

end NonVacuity

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter3.InvariantSubspacesViaOrthogonalProjectionCommutation
