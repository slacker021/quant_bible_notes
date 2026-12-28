import Mathlib

/-!
# Proof of the Riesz Representation Theorem via Orthogonal Complements

Formalization of `Proof of the Riesz Representation Theorem via Orthogonal Complements.md`.

Let `𝕜` be `ℝ` or `ℂ` (`RCLike 𝕜`), `V` a finite-dimensional inner product space over `𝕜`,
and `V' = V →ₗ[𝕜] 𝕜` its dual space. Note that Mathlib's `inner 𝕜 x y` is conjugate-linear
in the first slot and linear in the second slot, so the math-convention pairing
`⟨u, v⟩` (linear in `u`, conjugate-linear in `v`) is `inner 𝕜 v u`.

For each `v : V`, define `φ v : V →ₗ[𝕜] 𝕜` by `φ v u = inner 𝕜 v u`, and
`Φ : V → (V →ₗ[𝕜] 𝕜)` by `Φ v = φ v`.
We prove:
1. Linearity of `φ v` (so `Φ` is well-defined), additivity and conjugate-linearity of `Φ`,
   and injectivity of `Φ`.
2. Basis-free surjectivity (hence bijectivity) of `Φ` via orthogonal complements.
3. Alternative real-case proof via dimension counting (`ΦRealEquiv`).
4. Dual basis correspondence for orthonormal bases.
5. Explicit non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.
-/

noncomputable section

namespace QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements

section Setup

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- For each `v : V`, the linear functional `φ_v(u) := ⟨u, v⟩ = inner 𝕜 v u`. -/
def phi (v : V) : V →ₗ[𝕜] 𝕜 where
  toFun u := inner 𝕜 v u
  map_add' u₁ u₂ := inner_add_right v u₁ u₂
  map_smul' c u := by
    simp [inner_smul_right]

/-- The Riesz correspondence `Φ : V → V'` sending `v ↦ φ_v`. -/
def Phi (v : V) : V →ₗ[𝕜] 𝕜 := phi v

@[simp]
theorem phi_apply (v u : V) : phi (𝕜 := 𝕜) v u = inner 𝕜 v u := rfl

@[simp]
theorem Phi_apply (v u : V) : Phi (𝕜 := 𝕜) v u = inner 𝕜 v u := rfl

/-- Additivity of `Φ`: `φ_{v₁ + v₂} = φ_{v₁} + φ_{v₂}`. -/
theorem Phi_add (v₁ v₂ : V) :
    Phi (𝕜 := 𝕜) (v₁ + v₂) = Phi (𝕜 := 𝕜) v₁ + Phi (𝕜 := 𝕜) v₂ := by
  ext u
  simp [inner_add_left]

/-- Conjugate-homogeneity of `Φ`: `φ_{λ v} = conj(λ) φ_v`. -/
theorem Phi_smul (c : 𝕜) (v : V) :
    Phi (𝕜 := 𝕜) (c • v) = (starRingEnd 𝕜 c) • Phi (𝕜 := 𝕜) v := by
  ext u
  simp [inner_smul_left]

/-- `Φ` is injective on any inner product space. -/
theorem Phi_injective : Function.Injective (Phi (𝕜 := 𝕜) (V := V)) := by
  intro v₁ v₂ h
  have hsub : ∀ u : V, inner 𝕜 (v₁ - v₂) u = 0 := by
    intro u
    have hu : inner 𝕜 v₁ u = inner 𝕜 v₂ u := congrFun (congrArg DFunLike.coe h) u
    rw [inner_sub_left, hu, sub_self]
  have hself : inner 𝕜 (v₁ - v₂) (v₁ - v₂) = 0 := hsub (v₁ - v₂)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hself)

end Setup

section OrthogonalComplementSurjectivity

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- Basis-free surjectivity of `Φ` via orthogonal complements. -/
theorem Phi_surjective : Function.Surjective (Phi (𝕜 := 𝕜) (V := V)) := by
  intro φ
  by_cases hφ : φ = 0
  · refine ⟨0, ?_⟩
    ext u
    simp [hφ]
  · -- Since `φ ≠ 0`, `ker φ ≠ ⊤`, so `(ker φ)ᗮ ≠ ⊥`.
    have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
      intro htop
      apply hφ
      ext u
      have : u ∈ LinearMap.ker φ := by rw [htop]; trivial
      exact this
    have horth_ne_bot : (LinearMap.ker φ)ᗮ ≠ ⊥ := by
      intro hbot
      have hsup : LinearMap.ker φ ⊔ (LinearMap.ker φ)ᗮ = ⊤ :=
        Submodule.sup_orthogonal_of_hasOrthogonalProjection
      rw [hbot, sup_bot_eq] at hsup
      exact hker_ne_top hsup
    obtain ⟨w, hw_orth, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne_bot
    have hφw_ne : φ w ≠ 0 := by
      intro h0
      have hw_ker : w ∈ LinearMap.ker φ := h0
      exact hw_ne (inner_self_eq_zero.mp (hw_orth w hw_ker))
    have hnorm_w_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    have hnorm_w_ne : (‖w‖ ^ 2 : ℝ) ≠ 0 := ne_of_gt hnorm_w_pos
    let v : V := (starRingEnd 𝕜 (φ w) / ((‖w‖ ^ 2 : ℝ) : 𝕜)) • w
    have hv_orth : v ∈ (LinearMap.ker φ)ᗮ := Submodule.smul_mem _ _ hw_orth
    have hφv : φ v = ((‖w‖ ^ 2 : ℝ) : 𝕜)⁻¹ * (starRingEnd 𝕜 (φ w) * φ w) := by
      dsimp [v]
      rw [map_smul, smul_eq_mul, div_eq_inv_mul, mul_assoc]
    have hφv_eq_norm : φ v = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
      have hnorm_v : ‖v‖ ^ 2 = ‖φ w‖ ^ 2 / ‖w‖ ^ 2 := by
        dsimp [v]
        rw [norm_smul, norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_of_pos hnorm_w_pos]
        field_simp [hnorm_w_ne]
      rw [hφv, hnorm_v, RCLike.conj_mul]
      push_cast
      field_simp [hnorm_w_ne]
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h0 : φ v = 0 := by rw [hv0, map_zero]
      rw [hφv] at h0
      have h1 : ((‖w‖ ^ 2 : ℝ) : 𝕜)⁻¹ ≠ 0 := by
        exact inv_ne_zero (by exact_mod_cast hnorm_w_ne)
      have h2 : starRingEnd 𝕜 (φ w) ≠ 0 := by
        intro hc
        exact hφw_ne (by simpa using congrArg (starRingEnd 𝕜) hc)
      exact mul_ne_zero h1 (mul_ne_zero h2 hφw_ne) h0
    have hφv_ne : φ v ≠ 0 := by
      rw [hφv_eq_norm]
      have : ‖v‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
      exact_mod_cast this
    refine ⟨v, ?_⟩
    ext u
    have hker_mem : u - (φ u / φ v) • v ∈ LinearMap.ker φ := by
      change φ (u - (φ u / φ v) • v) = 0
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hφv_ne, sub_self]
    have h_inner_zero : inner 𝕜 v (u - (φ u / φ v) • v) = 0 :=
      Submodule.inner_left_of_mem_orthogonal hker_mem hv_orth
    have hdecomp : u = (u - (φ u / φ v) • v) + (φ u / φ v) • v := by abel
    calc
      Phi (𝕜 := 𝕜) v u = inner 𝕜 v u := rfl
      _ = inner 𝕜 v ((u - (φ u / φ v) • v) + (φ u / φ v) • v) := by rw [← hdecomp]
      _ = inner 𝕜 v (u - (φ u / φ v) • v) + inner 𝕜 v ((φ u / φ v) • v) :=
        inner_add_right _ _ _
      _ = 0 + (φ u / φ v) * inner 𝕜 v v := by rw [h_inner_zero, inner_smul_right]
      _ = (φ u / φ v) * ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
        rw [zero_add, inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      _ = (φ u / φ v) * φ v := by rw [← hφv_eq_norm]
      _ = φ u := div_mul_cancel₀ _ hφv_ne

/-- `Φ : V → V'` is a bijection on any finite-dimensional inner product space. -/
theorem Phi_bijective : Function.Bijective (Phi (𝕜 := 𝕜) (V := V)) :=
  ⟨Phi_injective, Phi_surjective⟩

end OrthogonalComplementSurjectivity

section RealCaseDimensionCounting

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Over `ℝ`, `Φ` is a linear map `V →ₗ[ℝ] (V →ₗ[ℝ] ℝ)`. -/
def PhiReal : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) where
  toFun := Phi (𝕜 := ℝ)
  map_add' := Phi_add (𝕜 := ℝ)
  map_smul' c v := by
    simpa using Phi_smul (𝕜 := ℝ) c v

/-- Alternative real-case proof via dimension counting: `PhiReal` is a linear equivalence. -/
def PhiRealEquiv : V ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
  LinearEquiv.ofBijective (PhiReal (V := V)) <| by
    have hinj : Function.Injective (PhiReal (V := V)) := Phi_injective (𝕜 := ℝ) (V := V)
    have hdim : Module.finrank ℝ V = Module.finrank ℝ (V →ₗ[ℝ] ℝ) :=
      (Subspace.dual_finrank_eq (K := ℝ) (V := V)).symm
    have hsurj : Function.Surjective (PhiReal (V := V)) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj
    exact ⟨hinj, hsurj⟩

end RealCaseDimensionCounting

section DualBasisCorrespondence

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
variable {n : ℕ}

/-- Under `v ↦ φ_v`, an orthonormal basis satisfies the dual basis biorthogonality relation
`φ_{e_k}(e_j) = δ_{jk}`. -/
theorem orthonormal_dual_basis_correspondence (e : OrthonormalBasis (Fin n) 𝕜 V)
    (j k : Fin n) :
    Phi (𝕜 := 𝕜) (e k) (e j) = if j = k then 1 else 0 := by
  simp only [Phi_apply]
  split_ifs with h
  · rw [h, inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]
    simp
  · exact e.orthonormal.2 (Ne.symm h)

end DualBasisCorrespondence

section NonVacuityWitness

/-- Explicit non-vacuity witness on `ℝ²` with `φ(z₁, z₂) = 3 z₁ - 4 z₂` and `v = (3, -4)`. -/
theorem witness_R2 :
    let V := EuclideanSpace ℝ (Fin 2)
    let v : V := !₂[(3 : ℝ), -4]
    let φ : V →ₗ[ℝ] ℝ :=
      { toFun := fun z => 3 * z 0 - 4 * z 1
        map_add' := fun x y => by
          change 3 * (x.ofLp 0 + y.ofLp 0) - 4 * (x.ofLp 1 + y.ofLp 1) =
            (3 * x.ofLp 0 - 4 * x.ofLp 1) + (3 * y.ofLp 0 - 4 * y.ofLp 1)
          ring
        map_smul' := fun c x => by
          change 3 * (c * x.ofLp 0) - 4 * (c * x.ofLp 1) =
            c * (3 * x.ofLp 0 - 4 * x.ofLp 1)
          ring }
    Phi (𝕜 := ℝ) v = φ ∧
    (∀ j k : Fin 2,
      Phi (𝕜 := ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ k)
        (EuclideanSpace.basisFun (Fin 2) ℝ j) = if j = k then 1 else 0) := by
  refine ⟨?_, ?_⟩
  · ext z
    simp [Phi_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  · intro j k
    exact orthonormal_dual_basis_correspondence (EuclideanSpace.basisFun (Fin 2) ℝ) j k

end NonVacuityWitness

end QuantBible.LinearAnalysis1.Module6.Chapter3.RieszViaOrthogonalComplements
