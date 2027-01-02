-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.MultiFoldTensorProducts

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Theorem: Inner Product and Orthonormal Basis on Multi-Fold Tensor Products
# Markdown Proof:
  [[Proof of Inner Product and Orthonormal Basis on Multi-Fold Tensor Products]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note:
  `𝔽` is modeled as a field with `[RCLike 𝔽]`, covering both `ℝ` and `ℂ`.
  `V : Fin m → Type*` is a family of finite-dimensional nontrivial inner product spaces over `𝔽`.
  Mathlib's `InnerProductSpace.Core 𝔽 E` is conjugate-linear in the first slot
  and linear in the second slot; because complex conjugation is multiplicative,
  the defining identity
  `I.inner (pureTensor v) (pureTensor u) = ∏ k, inner 𝔽 (v k) (u k)`
  has the exact same form as in the Markdown proof.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

open scoped BigOperators InnerProductSpace

section MultiFoldTensorInnerProduct

variable {𝔽 : Type*} [RCLike 𝔽]
variable {m : ℕ}
variable {V : Fin m → Type*}
variable [∀ k, NormedAddCommGroup (V k)]
variable [∀ k, InnerProductSpace 𝔽 (V k)]
variable [∀ k, FiniteDimensional 𝔽 (V k)]
variable [∀ k, Nontrivial (V k)]

/--
Given orthonormal bases `e k` of each `V k`, the multi-fold tensor-product basis
`multiFoldTensorBasis (fun k => (e k).toBasis)` induces an `InnerProductSpace.Core`
on `MultiFoldTensor 𝔽 V` by pulling back the standard inner product on coordinate space.
-/
@[instance_reducible]
noncomputable def multiFoldTensorInnerCoreOfBasis
    (e : ∀ k, OrthonormalBasis (Fin (Module.finrank 𝔽 (V k))) 𝔽 (V k)) :
    InnerProductSpace.Core 𝔽 (MultiFoldTensor 𝔽 V) :=
  let b := multiFoldTensorBasis (fun k => (e k).toBasis)
  { inner := fun z y =>
      ∑ j : (∀ k, Fin (Module.finrank 𝔽 (V k))), starRingEnd 𝔽 (b.repr z j) * b.repr y j
    conj_inner_symm := by
      intro z y
      simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    re_inner_nonneg := by
      intro z
      simp only [map_sum]
      refine Finset.sum_nonneg fun j _ => ?_
      have h : RCLike.re (starRingEnd 𝔽 (b.repr z j) * b.repr z j) = ‖b.repr z j‖ ^ 2 := by
        rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
        exact RCLike.ofReal_re (‖b.repr z j‖ ^ 2)
      rw [h]
      positivity
    definite := by
      intro z hz
      have hre : RCLike.re
          (∑ j : (∀ k, Fin (Module.finrank 𝔽 (V k))), starRingEnd 𝔽 (b.repr z j) * b.repr z j) = 0 := by
        rw [hz, map_zero]
      rw [map_sum] at hre
      have hzero : ∀ j ∈ (Finset.univ : Finset (∀ k, Fin (Module.finrank 𝔽 (V k)))),
          RCLike.re (starRingEnd 𝔽 (b.repr z j) * b.repr z j) = 0 := by
        refine (Finset.sum_eq_zero_iff_of_nonneg fun j _ => ?_).mp hre
        have h : RCLike.re (starRingEnd 𝔽 (b.repr z j) * b.repr z j) = ‖b.repr z j‖ ^ 2 := by
          rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
          exact RCLike.ofReal_re (‖b.repr z j‖ ^ 2)
        rw [h]
        positivity
      have hrepr : b.repr z = 0 := by
        ext j
        have hj := hzero j (Finset.mem_univ j)
        have h : RCLike.re (starRingEnd 𝔽 (b.repr z j) * b.repr z j) = ‖b.repr z j‖ ^ 2 := by
          rw [mul_comm, RCLike.mul_conj, ← RCLike.ofReal_pow]
          exact RCLike.ofReal_re (‖b.repr z j‖ ^ 2)
        rw [h] at hj
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
      exact b.repr.injective (by simpa using hrepr)
    add_left := by
      intro z₁ z₂ y
      simp only [map_add, Finsupp.add_apply, add_mul, Finset.sum_add_distrib]
    smul_left := by
      intro z y r
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul, mul_assoc, Finset.mul_sum] }

/--
The coordinate of a pure tensor `pureTensor v` in the multi-fold tensor basis
is the product of the coordinates of each `v k` in the basis `e k`.
-/
theorem multiFoldTensorBasis_repr_pureTensor
    (e : ∀ k, Module.Basis (Fin (Module.finrank 𝔽 (V k))) 𝔽 (V k))
    (v : ∀ k, V k)
    (j : ∀ k, Fin (Module.finrank 𝔽 (V k))) :
    (multiFoldTensorBasis e).repr (pureTensor (F := 𝔽) v) j =
      ∏ k : Fin m, (e k).repr (v k) (j k) := by
  classical
  let b := multiFoldTensorBasis e
  have hsum := congrArg (fun T : MultiFoldTensor 𝔽 V => T (fun k => (e k).coord (j k)))
    (b.sum_repr (pureTensor (F := 𝔽) v))
  simp only [b, MultilinearMap.sum_apply, MultilinearMap.smul_apply, smul_eq_mul,
    multiFoldTensorBasis_apply, pureTensor_apply, Module.Basis.coord_apply] at hsum
  rw [Finset.sum_eq_single j] at hsum
  · simpa [(e _).repr_self] using hsum
  · intro r _ hne
    have hne' : ∃ k : Fin m, r k ≠ j k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hne' with ⟨k, hk⟩
    have hzero : ∏ i : Fin m, (e i).repr (e i (r i)) (j i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [(e k).repr_self, hk]
    rw [hzero, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/--
The inner product constructed from orthonormal bases `e k` satisfies the
multiplicative formula `⟨v₁ ⊗ ⋯ ⊗ vₘ, u₁ ⊗ ⋯ ⊗ uₘ⟩ = ∏ k, ⟨vₖ, uₖ⟩` on all pure tensors.
-/
theorem multiFoldTensorInnerCoreOfBasis_pureTensor
    (e : ∀ k, OrthonormalBasis (Fin (Module.finrank 𝔽 (V k))) 𝔽 (V k))
    (v u : ∀ k, V k) :
    (multiFoldTensorInnerCoreOfBasis e).inner (pureTensor (F := 𝔽) v) (pureTensor (F := 𝔽) u) =
      ∏ k : Fin m, inner 𝔽 (v k) (u k) := by
  let b := multiFoldTensorBasis (fun k => (e k).toBasis)
  change (∑ j : (∀ k, Fin (Module.finrank 𝔽 (V k))),
      starRingEnd 𝔽 (b.repr (pureTensor (F := 𝔽) v) j) *
        b.repr (pureTensor (F := 𝔽) u) j) =
    ∏ k : Fin m, inner 𝔽 (v k) (u k)
  simp_rw [b, multiFoldTensorBasis_repr_pureTensor, map_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun k i => starRingEnd 𝔽 ((e k).toBasis.repr (v k) i) * (e k).toBasis.repr (u k) i)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [← (e k).sum_inner_mul_inner (v k) (u k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [OrthonormalBasis.repr_apply_apply, inner_conj_symm]

/--
Uniqueness: any two inner products on `MultiFoldTensor 𝔽 V` satisfying
`⟨v₁ ⊗ ⋯ ⊗ vₘ, u₁ ⊗ ⋯ ⊗ uₘ⟩ = ∏ k, ⟨vₖ, uₖ⟩` on all pure tensors agree everywhere.
-/
theorem multiFoldTensorInnerCore_unique
    (I₁ I₂ : InnerProductSpace.Core 𝔽 (MultiFoldTensor 𝔽 V))
    (h₁ : ∀ v u : ∀ k, V k,
      I₁.inner (pureTensor (F := 𝔽) v) (pureTensor (F := 𝔽) u) =
        ∏ k : Fin m, inner 𝔽 (v k) (u k))
    (h₂ : ∀ v u : ∀ k, V k,
      I₂.inner (pureTensor (F := 𝔽) v) (pureTensor (F := 𝔽) u) =
        ∏ k : Fin m, inner 𝔽 (v k) (u k)) :
    ∀ z y : MultiFoldTensor 𝔽 V, I₁.inner z y = I₂.inner z y := by
  let e : ∀ k, OrthonormalBasis (Fin (Module.finrank 𝔽 (V k))) 𝔽 (V k) :=
    fun k => stdOrthonormalBasis 𝔽 (V k)
  let b := multiFoldTensorBasis (fun k => (e k).toBasis)
  have hsum_left : ∀ (I : InnerProductSpace.Core 𝔽 (MultiFoldTensor 𝔽 V))
      (s : Finset (∀ k, Fin (Module.finrank 𝔽 (V k))))
      (f : (∀ k, Fin (Module.finrank 𝔽 (V k))) → MultiFoldTensor 𝔽 V)
      (y : MultiFoldTensor 𝔽 V),
      I.inner (∑ i ∈ s, f i) y = ∑ i ∈ s, I.inner (f i) y := by
    intro I s f y
    classical
    induction s using Finset.induction_on with
    | empty =>
      have hz : I.inner 0 y = 0 := by
        have := I.smul_left 0 y 0
        simpa using this
      simpa using hz
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, I.add_left, ih, Finset.sum_insert ha]
  have hsum_right : ∀ (I : InnerProductSpace.Core 𝔽 (MultiFoldTensor 𝔽 V))
      (s : Finset (∀ k, Fin (Module.finrank 𝔽 (V k))))
      (z : MultiFoldTensor 𝔽 V)
      (f : (∀ k, Fin (Module.finrank 𝔽 (V k))) → MultiFoldTensor 𝔽 V),
      I.inner z (∑ i ∈ s, f i) = ∑ i ∈ s, I.inner z (f i) := by
    intro I s z f
    rw [← I.conj_inner_symm, hsum_left I s f z, map_sum]
    refine Finset.sum_congr rfl fun i _ => I.conj_inner_symm _ _
  have hsmul_right : ∀ (I : InnerProductSpace.Core 𝔽 (MultiFoldTensor 𝔽 V))
      (z y : MultiFoldTensor 𝔽 V) (r : 𝔽),
      I.inner z (r • y) = r * I.inner z y := by
    intro I z y r
    rw [← I.conj_inner_symm, I.smul_left, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, I.conj_inner_symm]
  intro z y
  rw [← b.sum_repr z, ← b.sum_repr y]
  rw [hsum_left I₁, hsum_left I₂]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [I₁.smul_left, I₂.smul_left]
  congr 1
  rw [hsum_right I₁, hsum_right I₂]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hsmul_right I₁, hsmul_right I₂]
  congr 1
  simp only [b, multiFoldTensorBasis_apply]
  rw [h₁, h₂]

/--
**Existence and Uniqueness of the Multi-Fold Tensor-Product Inner Product**:
For finite-dimensional nontrivial inner product spaces `V₁, …, Vₘ` over `𝔽 ∈ {ℝ, ℂ}`,
there exists an inner product on `V₁ ⊗ ⋯ ⊗ Vₘ` satisfying
`⟨v₁ ⊗ ⋯ ⊗ vₘ, u₁ ⊗ ⋯ ⊗ uₘ⟩ = ∏ k, ⟨vₖ, uₖ⟩`, and any two such inner products agree everywhere.
-/
theorem exists_and_unique_multiFoldTensor_innerProduct :
    (∃ I : InnerProductSpace.Core 𝔽 (MultiFoldTensor 𝔽 V),
      ∀ v u : ∀ k, V k,
        I.inner (pureTensor (F := 𝔽) v) (pureTensor (F := 𝔽) u) =
          ∏ k : Fin m, inner 𝔽 (v k) (u k)) ∧
    (∀ (I₁ I₂ : InnerProductSpace.Core 𝔽 (MultiFoldTensor 𝔽 V)),
      (∀ v u : ∀ k, V k,
        I₁.inner (pureTensor (F := 𝔽) v) (pureTensor (F := 𝔽) u) =
          ∏ k : Fin m, inner 𝔽 (v k) (u k)) →
      (∀ v u : ∀ k, V k,
        I₂.inner (pureTensor (F := 𝔽) v) (pureTensor (F := 𝔽) u) =
          ∏ k : Fin m, inner 𝔽 (v k) (u k)) →
      ∀ z y : MultiFoldTensor 𝔽 V, I₁.inner z y = I₂.inner z y) :=
  ⟨⟨multiFoldTensorInnerCoreOfBasis (fun k => stdOrthonormalBasis 𝔽 (V k)),
    multiFoldTensorInnerCoreOfBasis_pureTensor (fun k => stdOrthonormalBasis 𝔽 (V k))⟩,
   multiFoldTensorInnerCore_unique⟩

/--
**Norm Multiplicativity on Pure Tensors (squared form):**
`‖v₁ ⊗ ⋯ ⊗ vₘ‖² = ∏ k, ‖vₖ‖²`.
-/
theorem multiFoldTensor_norm_sq_pureTensor
    (e : ∀ k, OrthonormalBasis (Fin (Module.finrank 𝔽 (V k))) 𝔽 (V k))
    (v : ∀ k, V k) :
    RCLike.re ((multiFoldTensorInnerCoreOfBasis e).inner
      (pureTensor (F := 𝔽) v) (pureTensor (F := 𝔽) v)) =
      ∏ k : Fin m, ‖v k‖ ^ 2 := by
  rw [multiFoldTensorInnerCoreOfBasis_pureTensor]
  have hcast : (∏ k : Fin m, inner 𝔽 (v k) (v k)) =
      RCLike.ofReal (∏ k : Fin m, ‖v k‖ ^ 2) := by
    rw [RCLike.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
  rw [hcast, RCLike.ofReal_re]

/--
**Norm Multiplicativity on Pure Tensors:**
`‖v₁ ⊗ ⋯ ⊗ vₘ‖ = ∏ k, ‖vₖ‖`.
-/
theorem multiFoldTensor_norm_pureTensor
    (e : ∀ k, OrthonormalBasis (Fin (Module.finrank 𝔽 (V k))) 𝔽 (V k))
    (v : ∀ k, V k) :
    Real.sqrt (RCLike.re ((multiFoldTensorInnerCoreOfBasis e).inner
      (pureTensor (F := 𝔽) v) (pureTensor (F := 𝔽) v))) =
      ∏ k : Fin m, ‖v k‖ := by
  rw [multiFoldTensor_norm_sq_pureTensor]
  rw [Finset.prod_pow]
  exact Real.sqrt_sq (Finset.prod_nonneg fun k _ => norm_nonneg (v k))

/--
**Orthonormal Basis of `V₁ ⊗ ⋯ ⊗ Vₘ`:**
For any orthonormal bases `f k` of `V k` (not necessarily the ones used to define `I`),
the multi-fold tensor basis `{f^{(1)}_{j₁} ⊗ ⋯ ⊗ f^{(m)}_{jₘ}}` is orthonormal with
respect to `I = multiFoldTensorInnerCoreOfBasis e`.
-/
theorem multiFoldTensor_orthonormalBasis_inner
    (e f : ∀ k, OrthonormalBasis (Fin (Module.finrank 𝔽 (V k))) 𝔽 (V k))
    (j r : ∀ k, Fin (Module.finrank 𝔽 (V k))) :
    (multiFoldTensorInnerCoreOfBasis e).inner
      (multiFoldTensorBasis (fun k => (f k).toBasis) j)
      (multiFoldTensorBasis (fun k => (f k).toBasis) r) =
      if j = r then (1 : 𝔽) else 0 := by
  rw [multiFoldTensorBasis_apply, multiFoldTensorBasis_apply,
    multiFoldTensorInnerCoreOfBasis_pureTensor]
  by_cases h : j = r
  · subst h
    simp [(f _).orthonormal.1]
  · simp only [h, ↓reduceIte]
    have hne : ∃ k : Fin m, j k ≠ r k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hne with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) ((f k).orthonormal.2 hk)

end MultiFoldTensorInnerProduct

/--
Non-vacuity witness on `m = 3`, `V₁ = V₂ = V₃ = ℝ²` (`EuclideanSpace ℝ (Fin 2)`):
for `v₁ = (3, 4)`, `v₂ = (0, 2)`, `v₃ = (1, 1)`, the multi-fold tensor inner product gives
`‖v₁ ⊗ v₂ ⊗ v₃‖² = 200` and `‖v₁ ⊗ v₂ ⊗ v₃‖ = 10√2 = ‖v₁‖ ‖v₂‖ ‖v₃‖`,
and the 8 standard basis tensors are orthonormal.
-/
theorem multiFoldTensor_innerProduct_witness :
    let e : ∀ _ : Fin 3,
        OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
          (EuclideanSpace ℝ (Fin 2)) :=
      fun _ => stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
    let I := multiFoldTensorInnerCoreOfBasis e
    ∃ v : Fin 3 → EuclideanSpace ℝ (Fin 2),
      RCLike.re (I.inner (pureTensor (F := ℝ) v) (pureTensor (F := ℝ) v)) = 200 ∧
      Real.sqrt (RCLike.re (I.inner (pureTensor (F := ℝ) v) (pureTensor (F := ℝ) v))) =
        ∏ k : Fin 3, ‖v k‖ ∧
      ∀ j r : ∀ _ : Fin 3, Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        I.inner
          (multiFoldTensorBasis (fun k => (e k).toBasis) j)
          (multiFoldTensorBasis (fun k => (e k).toBasis) r) =
          if j = r then (1 : ℝ) else 0 := by
  let e : ∀ _ : Fin 3,
      OrthonormalBasis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
        (EuclideanSpace ℝ (Fin 2)) :=
    fun _ => stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
  let v₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![3, 4]
  let v₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 2]
  let v₃ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  let v : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![v₁, v₂, v₃]
  refine ⟨v, ?_, multiFoldTensor_norm_pureTensor e v,
    multiFoldTensor_orthonormalBasis_inner e e⟩
  rw [multiFoldTensor_norm_sq_pureTensor e v]
  simp only [Fin.prod_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have h1 : ‖v₁‖ ^ 2 = 25 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v₁, Fin.sum_univ_two]
    norm_num
  have h2 : ‖v₂‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v₂, Fin.sum_univ_two]
    norm_num
  have h3 : ‖v₃‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v₃, Fin.sum_univ_two]
    norm_num
  rw [h1, h2, h3]
  norm_num

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
