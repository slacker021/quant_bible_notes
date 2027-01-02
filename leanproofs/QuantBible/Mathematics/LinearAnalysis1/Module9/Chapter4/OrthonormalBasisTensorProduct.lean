-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basis
import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.TensorProductInnerProduct

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Theorem: Orthonormal Basis of Tensor Product of Inner Product Spaces
# Markdown Proof:
  [[Proof of Orthonormal Basis of Tensor Product of Inner Product Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note:
  `𝔽` is modeled as a field with `[RCLike 𝔽]`, covering both `ℝ` and `ℂ`.
  `V` and `W` are finite-dimensional inner product spaces over `𝔽`, with
  orthonormal bases `e : OrthonormalBasis (Fin m) 𝔽 V` and
  `f : OrthonormalBasis (Fin n) 𝔽 W`.
  The tensor-product inner product is given as an
  `I : InnerProductSpace.Core 𝔽 (TensorProduct 𝔽 V W)` satisfying
  `I.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x`.
  Notice the index-swap correction from the Markdown proof:
  `I.inner (e j ⊗ₜ[𝔽] f k) (e M ⊗ₜ[𝔽] f N) = if j = M ∧ k = N then 1 else 0`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

open scoped TensorProduct InnerProductSpace

section OrthonormalBasisTensorProduct

variable {𝔽 : Type*} [RCLike 𝔽]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W]

/--
For any two orthonormal bases `e` of `V` and `f` of `W`, and any tensor-product inner
product `I` on `V ⊗[𝔽] W` satisfying `⟨v ⊗ w, u ⊗ x⟩ = ⟨v, u⟩ ⟨w, x⟩`,
the doubly indexed family `{e j ⊗ f k}` satisfies the Kronecker-delta orthonormality
relation `⟨e j ⊗ f k, e M ⊗ f N⟩ = δ_{j,M} δ_{k,N}`.
-/
theorem tensorProduct_orthonormal_inner
    {m n : ℕ}
    (I : InnerProductSpace.Core 𝔽 (TensorProduct 𝔽 V W))
    (hI : ∀ (v u : V) (w x : W), I.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x)
    (e : OrthonormalBasis (Fin m) 𝔽 V)
    (f : OrthonormalBasis (Fin n) 𝔽 W)
    (j M : Fin m) (k N : Fin n) :
    I.inner (e j ⊗ₜ[𝔽] f k) (e M ⊗ₜ[𝔽] f N) = if j = M ∧ k = N then (1 : 𝔽) else 0 := by
  rw [hI]
  rw [orthonormal_iff_ite.mp e.orthonormal j M]
  rw [orthonormal_iff_ite.mp f.orthonormal k N]
  by_cases hj : j = M <;> by_cases hk : k = N <;> simp [hj, hk]

/--
**Orthonormal Basis of Tensor Product of Inner Product Spaces**:
Given orthonormal bases `e = (e₁, …, eₘ)` of `V` and `f = (f₁, …, fₙ)` of `W`,
and a tensor-product inner product `I` on `V ⊗[𝔽] W`, the tensor-product basis
`b = e.toBasis.tensorProduct f.toBasis` is a basis of `V ⊗[𝔽] W` with elements
`b (j, k) = e j ⊗ f k` that is orthonormal with respect to `I`.
-/
theorem orthonormalBasis_tensorProduct
    {m n : ℕ}
    (I : InnerProductSpace.Core 𝔽 (TensorProduct 𝔽 V W))
    (hI : ∀ (v u : V) (w x : W), I.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x)
    (e : OrthonormalBasis (Fin m) 𝔽 V)
    (f : OrthonormalBasis (Fin n) 𝔽 W) :
    ∃ b : Module.Basis (Fin m × Fin n) 𝔽 (TensorProduct 𝔽 V W),
      (∀ (j : Fin m) (k : Fin n), b (j, k) = e j ⊗ₜ[𝔽] f k) ∧
      (∀ (j M : Fin m) (k N : Fin n),
        I.inner (b (j, k)) (b (M, N)) = if j = M ∧ k = N then (1 : 𝔽) else 0) := by
  refine ⟨e.toBasis.tensorProduct f.toBasis, ?_, ?_⟩
  · intro j k
    simp [Module.Basis.tensorProduct_apply]
  · intro j M k N
    simp only [Module.Basis.tensorProduct_apply, OrthonormalBasis.coe_toBasis]
    exact tensorProduct_orthonormal_inner I hI e f j M k N

end OrthonormalBasisTensorProduct

/--
Non-vacuity witness on `V = W = ℝ²` (`EuclideanSpace ℝ (Fin 2)`):
`e₁ = (1/√2, 1/√2)`, `e₂ = (1/√2, -1/√2)` and `f₁ = (1, 0)`, `f₂ = (0, 1)`
yield an explicit orthonormal basis `{e j ⊗ f k}` of `ℝ² ⊗[ℝ] ℝ²`.
-/
theorem orthonormalBasis_tensorProduct_witness :
    ∃ (I : InnerProductSpace.Core ℝ
        (TensorProduct ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))))
      (e f : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (b : Module.Basis (Fin 2 × Fin 2) ℝ
        (TensorProduct ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))),
      (∀ j k : Fin 2, b (j, k) = e j ⊗ₜ[ℝ] f k) ∧
      (∀ j M k N : Fin 2,
        I.inner (b (j, k)) (b (M, N)) = if j = M ∧ k = N then (1 : ℝ) else 0) := by
  let f : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let c : ℝ := (Real.sqrt 2)⁻¹
  let e_vec : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![(EuclideanSpace.equiv (Fin 2) ℝ).symm ![c, c],
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![c, -c]]
  have he_ortho : Orthonormal ℝ e_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [e_vec, c, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct,
        EuclideanSpace.norm_eq]
    · norm_num
    · ring
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot he_ortho (by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h0 : inner ℝ (e_vec 0) x = 0 := hx (e_vec 0) (Submodule.subset_span ⟨0, rfl⟩)
      have h1 : inner ℝ (e_vec 1) x = 0 := hx (e_vec 1) (Submodule.subset_span ⟨1, rfl⟩)
      simp [e_vec, c, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct] at h0 h1
      have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
      have hx0 : x.ofLp 0 = 0 := by nlinarith
      have hx1 : x.ofLp 1 = 0 := by nlinarith
      ext k
      fin_cases k <;> simp [hx0, hx1])
  let I := tensorProductInnerCoreOfBasis f f
  have hI := tensorProductInnerCoreOfBasis_tmul f f
  obtain ⟨b, hb_eq, hb_ortho⟩ := orthonormalBasis_tensorProduct I hI e f
  exact ⟨I, e, f, b, hb_eq, hb_ortho⟩

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
