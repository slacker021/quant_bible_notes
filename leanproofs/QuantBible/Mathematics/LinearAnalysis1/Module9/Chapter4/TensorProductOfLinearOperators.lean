-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.TensorProductInnerProduct

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Theorem: Tensor Product of Linear Operators
# Markdown Proof:
  [[Proof of Tensor Product of Linear Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note:
  `𝔽` is modeled as a field with `[RCLike 𝔽]`, covering both `ℝ` and `ℂ`.
  `V` and `W` are finite-dimensional nonzero vector spaces (and inner product spaces
  for Part (d)) over `𝔽`. The tensor product operator `S ⊗ T` is Mathlib's
  `TensorProduct.map S T`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

open scoped TensorProduct InnerProductSpace

section TensorProductOfLinearOperators

variable {𝔽 : Type*} [RCLike 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W]

/--
**Part (a): Existence and Uniqueness of `S ⊗ T`**:
For linear operators `S ∈ L(V)` and `T ∈ L(W)`, there exists a unique linear operator
`L ∈ L(V ⊗ W)` such that `L (v ⊗ w) = (S v) ⊗ (T w)` for all `v ∈ V` and `w ∈ W`.
-/
theorem tensorProduct_map_exists_unique (S : V →ₗ[𝔽] V) (T : W →ₗ[𝔽] W) :
    ∃! (L : TensorProduct 𝔽 V W →ₗ[𝔽] TensorProduct 𝔽 V W),
      ∀ (v : V) (w : W), L (v ⊗ₜ[𝔽] w) = (S v) ⊗ₜ[𝔽] (T w) := by
  refine ⟨TensorProduct.map S T, ?_, ?_⟩
  · intro v w
    exact TensorProduct.map_tmul S T v w
  · intro L hL
    apply TensorProduct.ext'
    intro v w
    rw [hL, TensorProduct.map_tmul]

/--
**Part (b): Multiplicativity Under Composition**:
`(S₁ ⊗ T₁) ∘ (S₂ ⊗ T₂) = (S₁ ∘ S₂) ⊗ (T₁ ∘ T₂)`.
-/
theorem tensorProduct_map_comp
    (S₁ S₂ : V →ₗ[𝔽] V) (T₁ T₂ : W →ₗ[𝔽] W) :
    (TensorProduct.map S₁ T₁).comp (TensorProduct.map S₂ T₂) =
      TensorProduct.map (S₁.comp S₂) (T₁.comp T₂) := by
  apply TensorProduct.ext'
  intro v w
  simp

/--
The tensor product of identity operators is the identity operator on `V ⊗ W`.
-/
theorem tensorProduct_map_id :
    TensorProduct.map (LinearMap.id : V →ₗ[𝔽] V) (LinearMap.id : W →ₗ[𝔽] W) = LinearMap.id := by
  apply TensorProduct.ext'
  intro v w
  simp

/--
Helper: if `v ≠ 0` in `V` and `w ≠ 0` in `W` over a field `𝔽`, then `v ⊗ w ≠ 0` in `V ⊗ W`.
Proved by separating `v` and `w` with linear functionals `φ ∈ V'` and `τ ∈ W'` satisfying
`φ(v) = 1` and `τ(w) = 1`.
-/
theorem tmul_ne_zero_of_ne_zero
    [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W]
    {v : V} {w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    v ⊗ₜ[𝔽] w ≠ (0 : TensorProduct 𝔽 V W) := by
  let bV := Module.finBasis 𝔽 V
  let bW := Module.finBasis 𝔽 W
  have hvi : ∃ i, bV.repr v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (bV.repr.injective (by ext i; simpa using h i))
  have hwj : ∃ j, bW.repr w j ≠ 0 := by
    by_contra h
    push Not at h
    exact hw (bW.repr.injective (by ext j; simpa using h j))
  obtain ⟨i, hi⟩ := hvi
  obtain ⟨j, hj⟩ := hwj
  intro hzero
  have hrepr : (bV.tensorProduct bW).repr (v ⊗ₜ[𝔽] w) (i, j) = 0 := by
    rw [hzero, map_zero]
    simp
  rw [bV.tensorProduct_repr_tmul_apply bW v w i j] at hrepr
  exact mul_ne_zero hi hj (by simpa [mul_comm] using hrepr)

/--
**Part (c): Invertibility Characterization (forward direction)**:
If `S` and `T` are invertible (`LinearEquiv`), then `S ⊗ T` is invertible with
`(S ⊗ T)⁻¹ = S⁻¹ ⊗ T⁻¹`.
-/
theorem tensorProduct_map_bijective_of_bijective
    (S : V ≃ₗ[𝔽] V) (T : W ≃ₗ[𝔽] W) :
    Function.Bijective (TensorProduct.map S.toLinearMap T.toLinearMap) ∧
    (TensorProduct.map S.toLinearMap T.toLinearMap).comp
        (TensorProduct.map S.symm.toLinearMap T.symm.toLinearMap) = LinearMap.id ∧
    (TensorProduct.map S.symm.toLinearMap T.symm.toLinearMap).comp
        (TensorProduct.map S.toLinearMap T.toLinearMap) = LinearMap.id := by
  have hright : (TensorProduct.map S.toLinearMap T.toLinearMap).comp
      (TensorProduct.map S.symm.toLinearMap T.symm.toLinearMap) = LinearMap.id := by
    rw [tensorProduct_map_comp]
    have hS : S.toLinearMap.comp S.symm.toLinearMap = LinearMap.id := by
      ext v; simp
    have hT : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by
      ext w; simp
    rw [hS, hT, tensorProduct_map_id]
  have hleft : (TensorProduct.map S.symm.toLinearMap T.symm.toLinearMap).comp
      (TensorProduct.map S.toLinearMap T.toLinearMap) = LinearMap.id := by
    rw [tensorProduct_map_comp]
    have hS : S.symm.toLinearMap.comp S.toLinearMap = LinearMap.id := by
      ext v; simp
    have hT : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by
      ext w; simp
    rw [hS, hT, tensorProduct_map_id]
  have hbij : Function.Bijective (TensorProduct.map S.toLinearMap T.toLinearMap) := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have := congr_arg (TensorProduct.map S.symm.toLinearMap T.symm.toLinearMap) hxy
      have hx := congr_fun (congr_arg DFunLike.coe hleft) x
      have hy := congr_fun (congr_arg DFunLike.coe hleft) y
      simpa using hx.symm.trans (this.trans hy)
    · intro y
      refine ⟨TensorProduct.map S.symm.toLinearMap T.symm.toLinearMap y, ?_⟩
      exact congr_fun (congr_arg DFunLike.coe hright) y
  exact ⟨hbij, hright, hleft⟩

/--
**Part (c): Invertibility Characterization (iff)**:
For finite-dimensional nonzero vector spaces `V` and `W` over `𝔽 ∈ {ℝ, ℂ}`,
`S ⊗ T` is bijective (invertible) if and only if both `S` and `T` are bijective.
-/
theorem tensorProduct_map_bijective_iff
    [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W] [Nontrivial V] [Nontrivial W]
    (S : V →ₗ[𝔽] V) (T : W →ₗ[𝔽] W) :
    Function.Bijective (TensorProduct.map S T) ↔
      Function.Bijective S ∧ Function.Bijective T := by
  constructor
  · intro hbij
    have hinj := hbij.1
    have hSinj : Function.Injective S := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      by_contra hv0
      obtain ⟨w, hw0⟩ := exists_ne (0 : W)
      have hvw0 : v ⊗ₜ[𝔽] w ≠ (0 : TensorProduct 𝔽 V W) := tmul_ne_zero_of_ne_zero hv0 hw0
      have hmap0 : TensorProduct.map S T (v ⊗ₜ[𝔽] w) = 0 := by
        rw [TensorProduct.map_tmul, LinearMap.mem_ker.mp hv, TensorProduct.zero_tmul]
      exact hvw0 (hinj (by simpa using hmap0))
    have hTinj : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro w hw
      by_contra hw0
      obtain ⟨v, hv0⟩ := exists_ne (0 : V)
      have hvw0 : v ⊗ₜ[𝔽] w ≠ (0 : TensorProduct 𝔽 V W) := tmul_ne_zero_of_ne_zero hv0 hw0
      have hmap0 : TensorProduct.map S T (v ⊗ₜ[𝔽] w) = 0 := by
        rw [TensorProduct.map_tmul, LinearMap.mem_ker.mp hw, TensorProduct.tmul_zero]
      exact hvw0 (hinj (by simpa using hmap0))
    exact ⟨⟨hSinj, LinearMap.injective_iff_surjective.mp hSinj⟩,
           ⟨hTinj, LinearMap.injective_iff_surjective.mp hTinj⟩⟩
  · rintro ⟨hS, hT⟩
    exact (tensorProduct_map_bijective_of_bijective
      (LinearEquiv.ofBijective S hS) (LinearEquiv.ofBijective T hT)).1

end TensorProductOfLinearOperators

section TensorProductAdjoint

variable {𝔽 : Type*} [RCLike 𝔽]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]

/--
**Part (d): Adjoint Identity**:
With respect to any inner product `I` on `V ⊗ W` satisfying
`I.inner (v ⊗ w) (u ⊗ x) = ⟨v, u⟩ ⟨w, x⟩`, the operator `S* ⊗ T*` is the adjoint of `S ⊗ T`:
`⟨(S ⊗ T) z, ζ⟩ = ⟨z, (S* ⊗ T*) ζ⟩` for all `z, ζ ∈ V ⊗ W`.
-/
theorem tensorProduct_map_adjoint_inner
    (I : InnerProductSpace.Core 𝔽 (TensorProduct 𝔽 V W))
    (hI : ∀ (v u : V) (w x : W), I.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x)
    (S : V →ₗ[𝔽] V) (T : W →ₗ[𝔽] W)
    (z ζ : TensorProduct 𝔽 V W) :
    I.inner (TensorProduct.map S T z) ζ =
      I.inner z (TensorProduct.map (LinearMap.adjoint S) (LinearMap.adjoint T) ζ) := by
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    induction ζ using TensorProduct.inductionOn with
    | tmul u x =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, hI, hI]
      rw [LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right]
    | add ζ₁ ζ₂ ih₁ ih₂ =>
      have hadd_left : ∀ (a b c : TensorProduct 𝔽 V W),
          I.inner a (b + c) = I.inner a b + I.inner a c := fun a b c => by
        rw [← I.conj_inner_symm, I.add_left, map_add, I.conj_inner_symm, I.conj_inner_symm]
      rw [hadd_left, map_add, hadd_left, ih₁, ih₂]
  | add z₁ z₂ ih₁ ih₂ =>
    rw [map_add, I.add_left, I.add_left, ih₁, ih₂]

end TensorProductAdjoint

/--
Non-vacuity witness on `V = W = ℂ²` (`EuclideanSpace ℂ (Fin 2)`):
`S(z₁, z₂) = (i z₁, 2 z₂)` and `T(w₁, w₂) = (3 w₁ + w₂, w₂)` are invertible,
their tensor product `S ⊗ T` is invertible, and `(S ⊗ T)* = S* ⊗ T*` holds with respect
to the tensor-product inner product.
-/
theorem tensorProduct_of_linear_operators_witness :
    ∃ (I : InnerProductSpace.Core ℂ
        (TensorProduct ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))))
      (S T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      Function.Bijective S ∧
      Function.Bijective T ∧
      Function.Bijective (TensorProduct.map S T) ∧
      ∀ z ζ, I.inner (TensorProduct.map S T z) ζ =
        I.inner z (TensorProduct.map (LinearMap.adjoint S) (LinearMap.adjoint T) ζ) := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let I := tensorProductInnerCoreOfBasis e e
  let S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => (EuclideanSpace.equiv (Fin 2) ℂ).symm ![Complex.I * z 0, 2 * z 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp [mul_left_comm] }
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun w => (EuclideanSpace.equiv (Fin 2) ℂ).symm ![3 * w 0 + w 1, w 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun r x => by
        ext i
        fin_cases i
        · simp; ring
        · simp }
  have hS : Function.Bijective S := by
    have hinj : Function.Injective S := by
      intro x y hxy
      ext i
      have hi := congr_arg (fun z => z i) hxy
      fin_cases i
      · have : Complex.I * x 0 = Complex.I * y 0 := by simpa [S] using hi
        exact mul_left_cancel₀ Complex.I_ne_zero this
      · have : (2 : ℂ) * x 1 = 2 * y 1 := by simpa [S] using hi
        exact mul_left_cancel₀ (by norm_num) this
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hT : Function.Bijective T := by
    have hinj : Function.Injective T := by
      intro x y hxy
      have h1 : x 1 = y 1 := by
        simpa [T] using congr_arg (fun z => z 1) hxy
      have h0 : 3 * x 0 + x 1 = 3 * y 0 + y 1 := by
        simpa [T] using congr_arg (fun z => z 0) hxy
      ext i
      fin_cases i
      · rw [h1] at h0
        have : (3 : ℂ) * x 0 = 3 * y 0 := add_right_cancel h0
        exact mul_left_cancel₀ (by norm_num) this
      · exact h1
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  refine ⟨I, S, T, hS, hT,
    (tensorProduct_map_bijective_iff S T).mpr ⟨hS, hT⟩,
    tensorProduct_map_adjoint_inner I (tensorProductInnerCoreOfBasis_tmul e e) S T⟩

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
