-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Theorem: Existence and Uniqueness of the Tensor-Product Inner Product
# Markdown Proof:
  [[Proof of Existence and Uniqueness of the Tensor-Product Inner Product]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note:
  `𝔽` is modeled as a field with `[RCLike 𝔽]`, covering both `ℝ` and `ℂ`.
  `V` and `W` are finite-dimensional inner product spaces over `𝔽`.
  Mathlib's `InnerProductSpace.Core 𝔽 E` is conjugate-linear in the first slot
  and linear in the second slot; because complex conjugation is multiplicative,
  the defining identity
  `I.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x`
  has the exact same form as in the Markdown proof.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

open scoped TensorProduct BigOperators InnerProductSpace

section TensorProductInnerProduct

variable {𝔽 : Type*} [RCLike 𝔽]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]

/--
Given orthonormal bases `e` of `V` and `f` of `W`, the tensor-product basis
`e.toBasis.tensorProduct f.toBasis` induces an `InnerProductSpace.Core` on `V ⊗[𝔽] W`
by pulling back the standard inner product on coordinate space.
-/
@[instance_reducible]
noncomputable def tensorProductInnerCoreOfBasis
    {m n : ℕ}
    (e : OrthonormalBasis (Fin m) 𝔽 V)
    (f : OrthonormalBasis (Fin n) 𝔽 W) :
    InnerProductSpace.Core 𝔽 (TensorProduct 𝔽 V W) :=
  let b := e.toBasis.tensorProduct f.toBasis
  { inner := fun z y =>
      ∑ p : Fin m × Fin n, starRingEnd 𝔽 (b.repr z p) * b.repr y p
    conj_inner_symm := by
      intro z y
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    re_inner_nonneg := by
      intro z
      simp only [map_sum]
      refine Finset.sum_nonneg fun p _ => ?_
      have h : RCLike.re (starRingEnd 𝔽 (b.repr z p) * b.repr z p) = ‖b.repr z p‖ ^ 2 := by
        rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
        exact RCLike.ofReal_re (‖b.repr z p‖ ^ 2)
      rw [h]
      positivity
    definite := by
      intro z hz
      have hre : RCLike.re (∑ p : Fin m × Fin n, starRingEnd 𝔽 (b.repr z p) * b.repr z p) = 0 := by
        rw [hz, map_zero]
      rw [map_sum] at hre
      have hzero : ∀ p ∈ (Finset.univ : Finset (Fin m × Fin n)),
          RCLike.re (starRingEnd 𝔽 (b.repr z p) * b.repr z p) = 0 := by
        refine (Finset.sum_eq_zero_iff_of_nonneg fun p _ => ?_).mp hre
        have h : RCLike.re (starRingEnd 𝔽 (b.repr z p) * b.repr z p) = ‖b.repr z p‖ ^ 2 := by
          rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
          exact RCLike.ofReal_re (‖b.repr z p‖ ^ 2)
        rw [h]
        positivity
      have hrepr : b.repr z = 0 := by
        ext p
        have hp := hzero p (Finset.mem_univ p)
        have h : RCLike.re (starRingEnd 𝔽 (b.repr z p) * b.repr z p) = ‖b.repr z p‖ ^ 2 := by
          rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
          exact RCLike.ofReal_re (‖b.repr z p‖ ^ 2)
        rw [h] at hp
        have hnorm : ‖b.repr z p‖ = 0 := sq_eq_zero_iff.mp hp
        exact norm_eq_zero.mp hnorm
      exact b.repr.injective (by simpa using hrepr)
    add_left := by
      intro z₁ z₂ y
      simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    smul_left := by
      intro z y r
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum] }

omit [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W] in
/--
The inner product constructed from orthonormal bases `e` and `f` satisfies the
multiplicative formula `⟨v ⊗ w, u ⊗ x⟩ = ⟨v, u⟩ ⟨w, x⟩` on all pure tensors.
-/
theorem tensorProductInnerCoreOfBasis_tmul
    {m n : ℕ}
    (e : OrthonormalBasis (Fin m) 𝔽 V)
    (f : OrthonormalBasis (Fin n) 𝔽 W)
    (v u : V) (w x : W) :
    (tensorProductInnerCoreOfBasis e f).inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) =
      inner 𝔽 v u * inner 𝔽 w x := by
  let b := e.toBasis.tensorProduct f.toBasis
  change (∑ p : Fin m × Fin n,
      starRingEnd 𝔽 (b.repr (v ⊗ₜ[𝔽] w) p) * b.repr (u ⊗ₜ[𝔽] x) p) =
    inner 𝔽 v u * inner 𝔽 w x
  have hrepr : ∀ (a : V) (c : W) (p : Fin m × Fin n),
      b.repr (a ⊗ₜ[𝔽] c) p = e.toBasis.repr a p.1 * f.toBasis.repr c p.2 := by
    intro a c p
    simpa [b, mul_comm] using e.toBasis.tensorProduct_repr_tmul_apply f.toBasis a c p.1 p.2
  simp_rw [hrepr, map_mul]
  rw [Fintype.sum_prod_type]
  have hfactor :
      (∑ j : Fin m, ∑ k : Fin n,
          (starRingEnd 𝔽 (e.toBasis.repr v j) * starRingEnd 𝔽 (f.toBasis.repr w k)) *
            (e.toBasis.repr u j * f.toBasis.repr x k)) =
      (∑ j : Fin m, starRingEnd 𝔽 (e.toBasis.repr v j) * e.toBasis.repr u j) *
      (∑ k : Fin n, starRingEnd 𝔽 (f.toBasis.repr w k) * f.toBasis.repr x k) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hfactor]
  have he : inner 𝔽 v u = ∑ j : Fin m, starRingEnd 𝔽 (e.toBasis.repr v j) * e.toBasis.repr u j := by
    rw [← e.sum_inner_mul_inner v u]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [OrthonormalBasis.repr_apply_apply, inner_conj_symm]
  have hf : inner 𝔽 w x = ∑ k : Fin n, starRingEnd 𝔽 (f.toBasis.repr w k) * f.toBasis.repr x k := by
    rw [← f.sum_inner_mul_inner w x]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [OrthonormalBasis.repr_apply_apply, inner_conj_symm]
  rw [he, hf]

omit [FiniteDimensional 𝔽 V] [FiniteDimensional 𝔽 W] in
/--
Uniqueness: any two inner products on `V ⊗[𝔽] W` that agree on all pure tensors
(in particular, both satisfy `⟨v ⊗ w, u ⊗ x⟩ = ⟨v, u⟩ ⟨w, x⟩`) are identical.
-/
theorem tensorProductInnerCore_unique
    (I₁ I₂ : InnerProductSpace.Core 𝔽 (TensorProduct 𝔽 V W))
    (h₁ : ∀ (v u : V) (w x : W), I₁.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x)
    (h₂ : ∀ (v u : V) (w x : W), I₂.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x) :
    ∀ z y : TensorProduct 𝔽 V W, I₁.inner z y = I₂.inner z y := by
  intro z y
  induction z using TensorProduct.inductionOn with
  | tmul v w =>
    induction y using TensorProduct.inductionOn with
    | tmul u x =>
      rw [h₁, h₂]
    | add y₁ y₂ ihy₁ ihy₂ =>
      have hadd₁ : I₁.inner (v ⊗ₜ[𝔽] w) (y₁ + y₂) =
          I₁.inner (v ⊗ₜ[𝔽] w) y₁ + I₁.inner (v ⊗ₜ[𝔽] w) y₂ := by
        rw [← I₁.conj_inner_symm, I₁.add_left, map_add, I₁.conj_inner_symm, I₁.conj_inner_symm]
      have hadd₂ : I₂.inner (v ⊗ₜ[𝔽] w) (y₁ + y₂) =
          I₂.inner (v ⊗ₜ[𝔽] w) y₁ + I₂.inner (v ⊗ₜ[𝔽] w) y₂ := by
        rw [← I₂.conj_inner_symm, I₂.add_left, map_add, I₂.conj_inner_symm, I₂.conj_inner_symm]
      rw [hadd₁, hadd₂, ihy₁, ihy₂]
  | add z₁ z₂ ihz₁ ihz₂ =>
    rw [I₁.add_left, I₂.add_left, ihz₁, ihz₂]

/--
**Existence and Uniqueness of the Tensor-Product Inner Product**:
For finite-dimensional inner product spaces `V` and `W` over `𝔽 ∈ {ℝ, ℂ}`,
there exists an inner product on `V ⊗[𝔽] W` satisfying
`⟨v ⊗ w, u ⊗ x⟩ = ⟨v, u⟩ ⟨w, x⟩` for all `v, u ∈ V` and `w, x ∈ W`,
and any two inner products with this property agree everywhere.
-/
theorem exists_and_unique_tensorProduct_innerProduct :
    (∃ I : InnerProductSpace.Core 𝔽 (TensorProduct 𝔽 V W),
      ∀ (v u : V) (w x : W), I.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x) ∧
    (∀ (I₁ I₂ : InnerProductSpace.Core 𝔽 (TensorProduct 𝔽 V W)),
      (∀ (v u : V) (w x : W), I₁.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x) →
      (∀ (v u : V) (w x : W), I₂.inner (v ⊗ₜ[𝔽] w) (u ⊗ₜ[𝔽] x) = inner 𝔽 v u * inner 𝔽 w x) →
      ∀ z y : TensorProduct 𝔽 V W, I₁.inner z y = I₂.inner z y) :=
  ⟨⟨tensorProductInnerCoreOfBasis (stdOrthonormalBasis 𝔽 V) (stdOrthonormalBasis 𝔽 W),
    tensorProductInnerCoreOfBasis_tmul (stdOrthonormalBasis 𝔽 V) (stdOrthonormalBasis 𝔽 W)⟩,
   tensorProductInnerCore_unique⟩

end TensorProductInnerProduct

/--
Non-vacuity witness on `V = W = ℂ²` (`EuclideanSpace ℂ (Fin 2)`):
for `v = (1, i)`, `u = (2, 1)`, `w = (0, 1)`, and `x = (1, -i)`,
the tensor-product inner product exists and evaluates to
`⟨v, u⟩ ⟨w, x⟩ = (2 - i)(-i) = -1 - 2i`.
(This is the complex conjugate of Axler's `2i - 1`, reflecting Mathlib's
conjugate-linearity in the first slot vs. Axler's linearity in the first slot.)
-/
theorem tensorProduct_innerProduct_witness :
    ∃ (I : InnerProductSpace.Core ℂ
        (TensorProduct ℂ (EuclideanSpace ℂ (Fin 2)) (EuclideanSpace ℂ (Fin 2))))
      (v u w x : EuclideanSpace ℂ (Fin 2)),
      I.inner (v ⊗ₜ[ℂ] w) (u ⊗ₜ[ℂ] x) = inner ℂ v u * inner ℂ w x ∧
      I.inner (v ⊗ₜ[ℂ] w) (u ⊗ₜ[ℂ] x) = (-1 : ℂ) - 2 * Complex.I := by
  let e := EuclideanSpace.basisFun (Fin 2) ℂ
  let I := tensorProductInnerCoreOfBasis e e
  let v : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, Complex.I]
  let u : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![2, 1]
  let w : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![0, 1]
  let x : EuclideanSpace ℂ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℂ).symm ![1, -Complex.I]
  refine ⟨I, v, u, w, x, tensorProductInnerCoreOfBasis_tmul e e v u w x, ?_⟩
  rw [tensorProductInnerCoreOfBasis_tmul e e v u w x]
  simp [v, u, w, x, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  ring_nf
  rw [Complex.I_sq]
  ring

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
