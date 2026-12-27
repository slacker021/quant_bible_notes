import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Basic.Real.Basic

/-!
# Nullity and Rank of Left-Multiplication on Operator Spaces

Given a finite-dimensional vector space `V` over a field `𝔽` and a linear operator `S : V →ₗ[𝔽] V`,
define the left-multiplication operator `𝒜 : L(V) →ₗ[𝔽] L(V)` by `𝒜(T) = S ∘ T`.
We prove:
1. `dim ker 𝒜 = dim V * dim ker S`
2. `dim range 𝒜 = dim V * dim range S`
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

open Module

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]

/-- Left-multiplication operator `𝒜(T) := S ∘ T` on `L(V)`. -/
def leftMulOp (S : V →ₗ[𝔽] V) : (V →ₗ[𝔽] V) →ₗ[𝔽] (V →ₗ[𝔽] V) :=
  LinearMap.llcomp 𝔽 V V V S

omit [Module.Finite 𝔽 V] in
@[simp]
lemma leftMulOp_apply (S T : V →ₗ[𝔽] V) : leftMulOp S T = S.comp T := rfl

/-- Linear isomorphism `L(V, ker S) ≃ₗ[𝔽] ker (leftMulOp S)`. -/
noncomputable def equivKerLeftMul (S : V →ₗ[𝔽] V) :
    (V →ₗ[𝔽] LinearMap.ker S) ≃ₗ[𝔽] LinearMap.ker (leftMulOp S) where
  toFun R :=
    ⟨(LinearMap.ker S).subtype.comp R, by
      ext v
      exact LinearMap.mem_ker.mp (R v).property⟩
  invFun T :=
    T.val.codRestrict (LinearMap.ker S) fun v => by
      have hT : S.comp T.val = 0 := LinearMap.mem_ker.mp T.property
      have hv : S (T.val v) = 0 := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hT v
      exact LinearMap.mem_ker.mpr hv
  left_inv R := by
    ext v
    rfl
  right_inv T := by
    ext v
    rfl
  map_add' R₁ R₂ := by
    ext v
    rfl
  map_smul' c R := by
    ext v
    rfl

/-- Proposition 1: `dim ker (leftMulOp S) = dim V * dim ker S`. -/
theorem finrank_ker_leftMulOp (S : V →ₗ[𝔽] V) :
    finrank 𝔽 (LinearMap.ker (leftMulOp S)) = finrank 𝔽 V * finrank 𝔽 (LinearMap.ker S) := by
  rw [← (equivKerLeftMul S).finrank_eq, Module.finrank_linearMap]

/-- Linear isomorphism `L(V, range S) ≃ₗ[𝔽] range (leftMulOp S)`. -/
noncomputable def equivRangeLeftMul (S : V →ₗ[𝔽] V) :
    (V →ₗ[𝔽] LinearMap.range S) ≃ₗ[𝔽] LinearMap.range (leftMulOp S) where
  toFun R :=
    ⟨(LinearMap.range S).subtype.comp R, by
      let b := Basis.ofVectorSpace 𝔽 (LinearMap.range S)
      let g : LinearMap.range S →ₗ[𝔽] V :=
        b.constr 𝔽 fun i => Classical.choose (b i).property
      have hg : S.comp g = (LinearMap.range S).subtype := by
        apply b.ext
        intro i
        simp only [LinearMap.comp_apply, g, Basis.constr_basis, Submodule.coe_subtype]
        exact Classical.choose_spec (b i).property
      refine ⟨g.comp R, ?_⟩
      ext v
      have hgv : S (g (R v)) = (R v).val := by
        simpa [LinearMap.comp_apply] using LinearMap.congr_fun hg (R v)
      exact hgv⟩
  invFun Q :=
    Q.val.codRestrict (LinearMap.range S) fun v => by
      obtain ⟨T, hT⟩ := Q.property
      refine ⟨T v, ?_⟩
      simpa [leftMulOp_apply, LinearMap.comp_apply] using LinearMap.congr_fun hT v
  left_inv R := by
    ext v
    rfl
  right_inv Q := by
    ext v
    rfl
  map_add' R₁ R₂ := by
    ext v
    rfl
  map_smul' c R := by
    ext v
    rfl

/-- Proposition 2: `dim range (leftMulOp S) = dim V * dim range S`. -/
theorem finrank_range_leftMulOp (S : V →ₗ[𝔽] V) :
    finrank 𝔽 (LinearMap.range (leftMulOp S)) = finrank 𝔽 V * finrank 𝔽 (LinearMap.range S) := by
  rw [← (equivRangeLeftMul S).finrank_eq, Module.finrank_linearMap]

/-- Non-degenerate witness on `ℝ²`: projection onto the first coordinate `S(x₀, x₁) = (x₀, 0)`. -/
def projFirstCoord : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun x i := if i = 0 then x 0 else 0
  map_add' x y := by
    ext i
    by_cases h : i = 0 <;> simp [h]
  map_smul' c x := by
    ext i
    by_cases h : i = 0 <;> simp [h]

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4
