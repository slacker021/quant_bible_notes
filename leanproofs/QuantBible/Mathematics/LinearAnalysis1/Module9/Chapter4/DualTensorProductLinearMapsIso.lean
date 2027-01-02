import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Basic.Real.Basic

/-!
# Canonical Isomorphism Between Dual Tensor Product and Linear Maps

Formalization of `Proof of Canonical Isomorphism Between Dual Tensor Product and Linear Maps.md`
(Module 9, Chapter 4).

For finite-dimensional vector spaces `V` and `W` over a field `F`, the canonical bilinear map
`Γ : (Module.Dual F V) →ₗ[F] W →ₗ[F] (V →ₗ[F] W)` given by `Γ φ w v = φ v • w` induces a unique
linear map `Φ : Module.Dual F V ⊗[F] W →ₗ[F] (V →ₗ[F] W)` (`dualTensorHom F V W`) satisfying
`Φ (φ ⊗ₜ[F] w) v = φ v • w`. Every simple tensor maps to a linear map of rank at most `1`
(rank `0` if `φ = 0` or `w = 0`, rank `1` otherwise), and `Φ` is a canonical linear isomorphism.
-/

open scoped TensorProduct

namespace QuantBible.LinearAnalysis1.Module9.Chapter4

section General

variable {F V W : Type*} [Field F]
  [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- The canonical bilinear map `Γ(φ, w)(v) = φ(v) • w`. -/
noncomputable def gammaMap : Module.Dual F V →ₗ[F] W →ₗ[F] (V →ₗ[F] W) :=
  LinearMap.smulRightₗ

/-- Explicit evaluation formula for `gammaMap`. -/
@[simp]
theorem gammaMap_apply (φ : Module.Dual F V) (w : W) (v : V) :
    gammaMap φ w v = φ v • w := rfl

/-- The canonical linear map `Φ : V' ⊗ W →ₗ[F] (V →ₗ[F] W)` induced by `Γ`. -/
noncomputable def phiMap : Module.Dual F V ⊗[F] W →ₗ[F] (V →ₗ[F] W) :=
  dualTensorHom F V W

/-- Evaluation of `phiMap` on a simple tensor `φ ⊗ₜ w`. -/
@[simp]
theorem phiMap_tmul (φ : Module.Dual F V) (w : W) (v : V) :
    phiMap (φ ⊗ₜ[F] w) v = φ v • w := rfl

/-- Uniqueness of `phiMap` as a linear map satisfying `Ψ (φ ⊗ₜ w) = gammaMap φ w`. -/
theorem phiMap_unique (Ψ : Module.Dual F V ⊗[F] W →ₗ[F] (V →ₗ[F] W))
    (hΨ : ∀ (φ : Module.Dual F V) (w : W), Ψ (φ ⊗ₜ[F] w) = gammaMap φ w) :
    Ψ = phiMap := by
  apply TensorProduct.ext'
  intro φ w
  exact hΨ φ w

/-- The range of `Φ(φ ⊗ₜ w)` is always contained in `span {w}`. -/
theorem range_phiMap_tmul_le (φ : Module.Dual F V) (w : W) :
    LinearMap.range (phiMap (φ ⊗ₜ[F] w)) ≤ Submodule.span F {w} := by
  rintro _ ⟨v, rfl⟩
  exact Submodule.smul_mem _ (φ v) (Submodule.mem_span_singleton_self w)

/-- If `φ = 0` or `w = 0`, then `Φ(φ ⊗ₜ w)` has range `⊥`. -/
theorem range_phiMap_tmul_eq_bot {φ : Module.Dual F V} {w : W} (h : φ = 0 ∨ w = 0) :
    LinearMap.range (phiMap (φ ⊗ₜ[F] w)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro _ ⟨v, rfl⟩
  rcases h with rfl | rfl <;> simp

/-- If `φ ≠ 0` and `w ≠ 0`, then `Φ(φ ⊗ₜ w)` has range `span {w}`. -/
theorem range_phiMap_tmul_eq_span {φ : Module.Dual F V} {w : W} (hφ : φ ≠ 0) :
    LinearMap.range (phiMap (φ ⊗ₜ[F] w)) = Submodule.span F {w} := by
  apply le_antisymm (range_phiMap_tmul_le φ w)
  rw [Submodule.span_singleton_le_iff_mem]
  have ⟨v₀, hv₀⟩ : ∃ v₀ : V, φ v₀ ≠ 0 := by
    by_contra h
    push Not at h
    apply hφ
    ext v
    exact h v
  refine ⟨(φ v₀)⁻¹ • v₀, ?_⟩
  simp [smul_smul, inv_mul_cancel₀ hv₀]

/-- If `φ ≠ 0` and `w ≠ 0`, then `finrank (range (Φ(φ ⊗ₜ w))) = 1`. -/
theorem finrank_range_phiMap_tmul_eq_one {φ : Module.Dual F V} {w : W}
    (hφ : φ ≠ 0) (hw : w ≠ 0) :
    Module.finrank F (LinearMap.range (phiMap (φ ⊗ₜ[F] w))) = 1 := by
  rw [range_phiMap_tmul_eq_span hφ, finrank_span_singleton hw]

/-- Rank bound on simple tensors: `finrank (range (Φ(φ ⊗ₜ w))) ≤ 1`. -/
theorem finrank_range_phiMap_tmul_le_one (φ : Module.Dual F V) (w : W) :
    Module.finrank F (LinearMap.range (phiMap (φ ⊗ₜ[F] w))) ≤ 1 := by
  by_cases hφ : φ = 0
  · rw [range_phiMap_tmul_eq_bot (Or.inl hφ), finrank_bot]
    exact Nat.zero_le 1
  · by_cases hw : w = 0
    · rw [range_phiMap_tmul_eq_bot (Or.inr hw), finrank_bot]
      exact Nat.zero_le 1
    · exact le_of_eq (finrank_range_phiMap_tmul_eq_one hφ hw)

end General

section FiniteDimensional

variable {F V W : Type*} [Field F]
  [AddCommGroup V] [Module F V] [Module.Finite F V]
  [AddCommGroup W] [Module F W]

/-- The canonical linear isomorphism `V' ⊗ W ≃ₗ[F] (V →ₗ[F] W)` for finite-dimensional spaces. -/
noncomputable def phiEquiv : Module.Dual F V ⊗[F] W ≃ₗ[F] (V →ₗ[F] W) :=
  dualTensorHomEquiv F V W

/-- The underlying linear map of `phiEquiv` is `phiMap`. -/
@[simp]
theorem phiEquiv_toLinearMap : (phiEquiv (F := F) (V := V) (W := W)).toLinearMap = phiMap :=
  rfl

/-- `phiMap` is bijective for finite-dimensional `V` and `W`. -/
theorem phiMap_bijective : Function.Bijective (phiMap (F := F) (V := V) (W := W)) :=
  (phiEquiv (F := F) (V := V) (W := W)).bijective

/-- Dimension equality `dim(V' ⊗ W) = dim(Hom(V, W))`. -/
theorem finrank_dual_tensor_eq_finrank_hom :
    Module.finrank F (Module.Dual F V ⊗[F] W) = Module.finrank F (V →ₗ[F] W) :=
  (phiEquiv (F := F) (V := V) (W := W)).finrank_eq

end FiniteDimensional

section NonVacuityWitness

/-- Explicit non-vacuity witness on `ℝ²`: `φ(x) = x₀ + 2x₁` and `w = (3, -1)`. -/
def witnessPhi : Module.Dual ℝ (Fin 2 → ℝ) :=
  LinearMap.proj (0 : Fin 2) + (2 : ℝ) • LinearMap.proj (1 : Fin 2)

/-- Explicit target vector `w = (3, -1) ∈ ℝ²`. -/
def witnessW : Fin 2 → ℝ := ![3, -1]

/-- Evaluation of the witness map on `(x₀, x₁)`. -/
theorem witness_apply (x : Fin 2 → ℝ) :
    phiMap (witnessPhi ⊗ₜ[ℝ] witnessW) x = (x 0 + 2 * x 1) • witnessW := by
  simp [witnessPhi, phiMap_tmul]

/-- The witness functional `φ` is nonzero. -/
theorem witnessPhi_ne_zero : witnessPhi ≠ 0 := by
  intro h
  have := congrArg (fun f : Module.Dual ℝ (Fin 2 → ℝ) => f ![1, 0]) h
  simp [witnessPhi] at this

/-- The witness vector `w` is nonzero. -/
theorem witnessW_ne_zero : witnessW ≠ 0 := by
  intro h
  have := congrFun h 0
  norm_num [witnessW] at this

/-- The witness image `Φ(φ ⊗ₜ w)` has one-dimensional range `span {w}`. -/
theorem witness_finrank_range :
    Module.finrank ℝ (LinearMap.range (phiMap (witnessPhi ⊗ₜ[ℝ] witnessW))) = 1 :=
  finrank_range_phiMap_tmul_eq_one witnessPhi_ne_zero witnessW_ne_zero

/-- Dimension check for the witness space: `dim((ℝ²)' ⊗ ℝ²) = 4 = dim(Hom(ℝ², ℝ²))`. -/
theorem witness_finrank_eq_four :
    Module.finrank ℝ (Module.Dual ℝ (Fin 2 → ℝ) ⊗[ℝ] (Fin 2 → ℝ)) = 4 ∧
      Module.finrank ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 4 := by
  have hhom : Module.finrank ℝ ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 4 := by
    rw [(LinearMap.toMatrix' (R := ℝ) (m := Fin 2) (n := Fin 2)).finrank_eq]
    change Module.finrank ℝ (Fin 2 → Fin 2 → ℝ) = 4
    simp [Module.finrank_pi_fintype]
  exact ⟨by rw [finrank_dual_tensor_eq_finrank_hom, hhom], hhom⟩

end NonVacuityWitness

end QuantBible.LinearAnalysis1.Module9.Chapter4
