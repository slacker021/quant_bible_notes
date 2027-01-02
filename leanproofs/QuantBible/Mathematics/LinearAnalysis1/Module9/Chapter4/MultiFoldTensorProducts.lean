-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Theorem: Dimension, Basis, and Universal Property of Multi-Fold Tensor Products
# Markdown Proof:
  [[Proof of Dimension, Basis, and Universal Property of Multi-Fold Tensor Products]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024 (9.87, 9.89, 9.90, 9.92)
# Signature Fidelity Note:
  The scalar field is any field `F` (covering both `ℝ` and `ℂ`). We let `m : ℕ` with `1 < m`
  and `V : Fin m → Type*` be a family of finite-dimensional vector spaces over `F` with bases
  `e k : Module.Basis (Fin (n k)) F (V k)` where `n k := Module.finrank F (V k)`.
  The space of `m`-linear functionals `ℬ(V₁, …, Vₘ)` is modeled as
  `MultilinearMap (RingHom.id F) V F`, and the `m`-fold tensor product
  `V₁ ⊗ ⋯ ⊗ Vₘ := ℬ(V₁', …, Vₘ')` is modeled as
  `MultiFoldTensor F V := MultilinearMap (RingHom.id F) (fun k => Module.Dual F (V k)) F`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

open scoped BigOperators

section General

variable {F : Type*} [Field F]
variable {m : ℕ}
variable {V : Fin m → Type*} [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)]

-- Zone 3: Definitions

/-- The `m`-fold tensor product `V₁ ⊗ ⋯ ⊗ Vₘ := ℬ(V₁', …, Vₘ')`. -/
abbrev MultiFoldTensor (F : Type*) [Field F] {m : ℕ}
    (V : Fin m → Type*) [∀ k, AddCommGroup (V k)] [∀ k, Module F (V k)] :=
  MultilinearMap (RingHom.id F) (fun k => Module.Dual F (V k)) F

/-- The pure tensor `v₁ ⊗ ⋯ ⊗ vₘ ∈ V₁ ⊗ ⋯ ⊗ Vₘ`, acting by `(v₁ ⊗ ⋯ ⊗ vₘ)(φ) = ∏ k, φ k (v k)`. -/
def pureTensor (v : ∀ k, V k) : MultiFoldTensor F V where
  toFun φ := ∏ k : Fin m, φ k (v k)
  map_update_add' := by
    intro _ φ r ψ₁ ψ₂
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun k => Function.update φ r (ψ₁ + ψ₂) k (v k)) (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => Function.update φ r ψ₁ k (v k)) (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => Function.update φ r ψ₂ k (v k)) (Finset.mem_univ r)]
    have hrest : ∀ ψ : Module.Dual F (V r),
        ∏ k ∈ Finset.univ.erase r, Function.update φ r ψ k (v k) =
        ∏ k ∈ Finset.univ.erase r, φ k (v k) := by
      intro ψ
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [Function.update, Finset.ne_of_mem_erase hk]
    rw [hrest (ψ₁ + ψ₂), hrest ψ₁, hrest ψ₂]
    simp [Function.update, add_mul]
  map_update_smul' := by
    intro _ φ r c ψ
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun k => Function.update φ r (c • ψ) k (v k)) (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => Function.update φ r ψ k (v k)) (Finset.mem_univ r)]
    have hrest : ∀ χ : Module.Dual F (V r),
        ∏ k ∈ Finset.univ.erase r, Function.update φ r χ k (v k) =
        ∏ k ∈ Finset.univ.erase r, φ k (v k) := by
      intro χ
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [Function.update, Finset.ne_of_mem_erase hk]
    rw [hrest (c • ψ), hrest ψ]
    simp [Function.update, mul_assoc]

@[simp]
lemma pureTensor_apply (v : ∀ k, V k) (φ : ∀ k, Module.Dual F (V k)) :
    pureTensor (F := F) v φ = ∏ k : Fin m, φ k (v k) := rfl

/-- The canonical `m`-linear tensor product map `τ : V₁ × ⋯ × Vₘ → V₁ ⊗ ⋯ ⊗ Vₘ`. -/
def pureTensorMap : MultilinearMap (RingHom.id F) V (MultiFoldTensor F V) where
  toFun v := pureTensor (F := F) v
  map_update_add' := by
    intro _ v r u w
    ext φ
    classical
    simp only [pureTensor_apply, add_apply]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => φ k (Function.update v r (u + w) k)) (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => φ k (Function.update v r u k)) (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => φ k (Function.update v r w k)) (Finset.mem_univ r)]
    have hrest : ∀ x : V r,
        ∏ k ∈ Finset.univ.erase r, φ k (Function.update v r x k) =
        ∏ k ∈ Finset.univ.erase r, φ k (v k) := by
      intro x
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [Function.update, Finset.ne_of_mem_erase hk]
    rw [hrest (u + w), hrest u, hrest w]
    simp [Function.update, map_add, add_mul]
  map_update_smul' := by
    intro _ v r c u
    ext φ
    classical
    simp only [pureTensor_apply, smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => φ k (Function.update v r (c • u) k)) (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => φ k (Function.update v r u k)) (Finset.mem_univ r)]
    have hrest : ∀ x : V r,
        ∏ k ∈ Finset.univ.erase r, φ k (Function.update v r x k) =
        ∏ k ∈ Finset.univ.erase r, φ k (v k) := by
      intro x
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [Function.update, Finset.ne_of_mem_erase hk]
    rw [hrest (c • u), hrest u]
    simp [Function.update, map_smul, mul_assoc]

@[simp]
lemma pureTensorMap_apply (v : ∀ k, V k) :
    pureTensorMap (F := F) (V := V) v = pureTensor (F := F) v := rfl

-- Zone 4: Axler 9.87 - Isomorphism and Dimension of `ℬ(V₁, …, Vₘ)`

/-- The elementary coordinate `m`-linear functional `v ↦ ∏ k, (e k).repr (v k) (j k)`. -/
noncomputable def basisCoordMultilinear
    {n : Fin m → ℕ}
    (e : ∀ k, Module.Basis (Fin (n k)) F (V k))
    (j : ∀ k, Fin (n k)) :
    MultilinearMap (RingHom.id F) V F where
  toFun v := ∏ k : Fin m, (e k).repr (v k) (j k)
  map_update_add' := by
    intro _ v r u w
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (e k).repr (Function.update v r (u + w) k) (j k)) (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (e k).repr (Function.update v r u k) (j k)) (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (e k).repr (Function.update v r w k) (j k)) (Finset.mem_univ r)]
    have hrest : ∀ x : V r,
        ∏ k ∈ Finset.univ.erase r, (e k).repr (Function.update v r x k) (j k) =
        ∏ k ∈ Finset.univ.erase r, (e k).repr (v k) (j k) := by
      intro x
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [Function.update, Finset.ne_of_mem_erase hk]
    rw [hrest (u + w), hrest u, hrest w]
    simp [Function.update, map_add, add_mul]
  map_update_smul' := by
    intro _ v r c u
    classical
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (e k).repr (Function.update v r (c • u) k) (j k)) (Finset.mem_univ r)]
    rw [← Finset.mul_prod_erase Finset.univ (fun k => (e k).repr (Function.update v r u k) (j k)) (Finset.mem_univ r)]
    have hrest : ∀ x : V r,
        ∏ k ∈ Finset.univ.erase r, (e k).repr (Function.update v r x k) (j k) =
        ∏ k ∈ Finset.univ.erase r, (e k).repr (v k) (j k) := by
      intro x
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [Function.update, Finset.ne_of_mem_erase hk]
    rw [hrest (c • u), hrest u]
    simp [Function.update, map_smul, mul_assoc]

@[simp]
lemma basisCoordMultilinear_apply
    {n : Fin m → ℕ}
    (e : ∀ k, Module.Basis (Fin (n k)) F (V k))
    (j : ∀ k, Fin (n k))
    (v : ∀ k, V k) :
    basisCoordMultilinear e j v = ∏ k : Fin m, (e k).repr (v k) (j k) := rfl

/--
Given a basis `e k` of each `V k` indexed by `Fin (n k)`, the linear isomorphism
`ℳ : ℬ(V₁, …, Vₘ) ≃ₗ[F] F^{n₁ × ⋯ × nₘ}` sending `β` to `(β(e₁_{j₁}, …, eₘ_{jₘ}))`.
-/
noncomputable def multilinearEquivArray
    {n : Fin m → ℕ}
    (e : ∀ k, Module.Basis (Fin (n k)) F (V k)) :
    MultilinearMap (RingHom.id F) V F ≃ₗ[F] ((∀ k, Fin (n k)) → F) where
  toFun β j := β (fun k => e k (j k))
  map_add' α β := by ext j; simp
  map_smul' c β := by ext j; simp
  invFun C := ∑ j : (∀ k, Fin (n k)), C j • basisCoordMultilinear e j
  left_inv β := by
    ext v
    classical
    simp only [sum_apply, smul_apply, smul_eq_mul, basisCoordMultilinear_apply]
    have hv : v = fun k => ∑ i : Fin (n k), (e k).repr (v k) i • e k i := by
      ext k; exact ((e k).sum_repr (v k)).symm
    conv_rhs => rw [hv]
    rw [MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [MultilinearMap.map_smul_univ, smul_eq_mul, RingHom.id_apply]
    ring
  right_inv C := by
    ext r
    classical
    simp only [sum_apply, smul_apply, smul_eq_mul, basisCoordMultilinear_apply]
    rw [Finset.sum_eq_single r]
    · simp [(e _).repr_self]
    · intro j _ hne
      have hne' : ∃ k : Fin m, j k ≠ r k := by
        by_contra h
        push Not at h
        exact hne (funext h)
      rcases hne' with ⟨k, hk⟩
      have hzero : ∏ i : Fin m, (e i).repr (e i (r i)) (j i) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
        simp [(e k).repr_self, hk.symm]
      rw [hzero, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr

/--
**Dimension of `ℬ(V₁, …, Vₘ)` (Axler 9.87):**
`dim ℬ(V₁, …, Vₘ) = ∏ k, dim Vₖ`.
-/
theorem finrank_multilinearMap
    [∀ k, Module.Finite F (V k)] :
    Module.finrank F (MultilinearMap (RingHom.id F) V F) = ∏ k : Fin m, Module.finrank F (V k) := by
  let e : ∀ k, Module.Basis (Fin (Module.finrank F (V k))) F (V k) :=
    fun k => Module.finBasis F (V k)
  rw [(multilinearEquivArray e).finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun F _),
    Fintype.card_pi]
  simp

-- Zone 5: Axler 9.89 & 9.90 - Dimension and Basis of `V₁ ⊗ ⋯ ⊗ Vₘ`

/--
**Dimension of `V₁ ⊗ ⋯ ⊗ Vₘ` (Axler 9.89):**
`dim (V₁ ⊗ ⋯ ⊗ Vₘ) = ∏ k, dim Vₖ`.
-/
theorem finrank_multiFoldTensor
    [∀ k, Module.Finite F (V k)] :
    Module.finrank F (MultiFoldTensor F V) = ∏ k : Fin m, Module.finrank F (V k) := by
  rw [finrank_multilinearMap]
  refine Finset.prod_congr rfl fun k _ => ?_
  exact Subspace.dual_finrank_eq

/--
The family of pure basis tensors `{e^{(1)}_{j₁} ⊗ ⋯ ⊗ e^{(m)}_{jₘ}}` is linearly independent
in `V₁ ⊗ ⋯ ⊗ Vₘ`.
-/
theorem linearIndependent_pureTensor_basis
    {n : Fin m → ℕ}
    (e : ∀ k, Module.Basis (Fin (n k)) F (V k)) :
    LinearIndependent F (fun j : (∀ k, Fin (n k)) => pureTensor (F := F) (fun k => e k (j k))) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro a ha r
  have heval := congrArg (fun T : MultiFoldTensor F V => T (fun k => (e k).coord (r k))) ha
  simp only [sum_apply, smul_apply, zero_apply, smul_eq_mul, pureTensor_apply] at heval
  rw [Finset.sum_eq_single r] at heval
  · simpa [Module.Basis.coord_apply, (e _).repr_self] using heval
  · intro j _ hne
    have hne' : ∃ k : Fin m, j k ≠ r k := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hne' with ⟨k, hk⟩
    have hzero : ∏ i : Fin m, (e i).coord (r i) (e i (j i)) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [Module.Basis.coord_apply, (e k).repr_self, hk]
    rw [hzero, mul_zero]
  · intro hr; exact absurd (Finset.mem_univ r) hr

/--
**Basis of `V₁ ⊗ ⋯ ⊗ Vₘ` (Axler 9.90):**
The pure basis tensors `{e^{(1)}_{j₁} ⊗ ⋯ ⊗ e^{(m)}_{jₘ}}` form a basis of `V₁ ⊗ ⋯ ⊗ Vₘ`.
-/
noncomputable def multiFoldTensorBasis
    [∀ k, Module.Finite F (V k)]
    [∀ k, Nontrivial (V k)]
    (e : ∀ k, Module.Basis (Fin (Module.finrank F (V k))) F (V k)) :
    Module.Basis (∀ k, Fin (Module.finrank F (V k))) F (MultiFoldTensor F V) :=
  haveI : Nonempty (∀ k, Fin (Module.finrank F (V k))) :=
    ⟨fun k => ⟨0, Module.finrank_pos⟩⟩
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_pureTensor_basis e)
    (by
      rw [finrank_multiFoldTensor, Fintype.card_pi]
      simp)

@[simp]
lemma multiFoldTensorBasis_apply
    [∀ k, Module.Finite F (V k)]
    [∀ k, Nontrivial (V k)]
    (e : ∀ k, Module.Basis (Fin (Module.finrank F (V k))) F (V k))
    (j : ∀ k, Fin (Module.finrank F (V k))) :
    multiFoldTensorBasis e j = pureTensor (F := F) (fun k => e k (j k)) := by
  simp [multiFoldTensorBasis]

-- Zone 6: Axler 9.92 - Universal Property for `m`-Linear Maps

/--
**Universal Property Part (a) (Axler 9.92(a)):**
Every `m`-linear map `Γ : V₁ × ⋯ × Vₘ → U` factors uniquely through `pureTensor` as
`Γ(v) = Γ̂(v₁ ⊗ ⋯ ⊗ vₘ)` for a unique linear map `Γ̂ : V₁ ⊗ ⋯ ⊗ Vₘ →ₗ[F] U`.
-/
theorem universal_property_existsUnique_linearMap
    [∀ k, Module.Finite F (V k)]
    [∀ k, Nontrivial (V k)]
    {U : Type*} [AddCommGroup U] [Module F U]
    (Γ : MultilinearMap (RingHom.id F) V U) :
    ∃! L : MultiFoldTensor F V →ₗ[F] U,
      ∀ v : ∀ k, V k, L (pureTensor (F := F) v) = Γ v := by
  classical
  let e : ∀ k, Module.Basis (Fin (Module.finrank F (V k))) F (V k) :=
    fun k => Module.finBasis F (V k)
  let B := multiFoldTensorBasis e
  let L₀ : MultiFoldTensor F V →ₗ[F] U :=
    B.constr F (fun j => Γ (fun k => e k (j k)))
  refine ⟨L₀, ?_, ?_⟩
  · intro v
    have hv : v = fun k => ∑ i : Fin (Module.finrank F (V k)), (e k).repr (v k) i • e k i := by
      ext k; exact ((e k).sum_repr (v k)).symm
    conv_lhs => rw [← pureTensorMap_apply, hv]
    conv_rhs => rw [hv]
    rw [MultilinearMap.map_sum_finset, map_sum, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [MultilinearMap.map_smul_univ, map_smul, pureTensorMap_apply, RingHom.id_apply]
    congr 1
    simpa [L₀, B, multiFoldTensorBasis_apply] using
      B.constr_basis F (fun j => Γ (fun k => e k (j k))) j
  · intro L hL
    refine B.ext fun j => ?_
    rw [multiFoldTensorBasis_apply, hL]
    simpa [L₀, B, multiFoldTensorBasis_apply] using
      (B.constr_basis F (fun j => Γ (fun k => e k (j k))) j).symm

/--
**Universal Property Part (b) (Axler 9.92(b)):**
Every linear map `T : V₁ ⊗ ⋯ ⊗ Vₘ →ₗ[F] U` induces a unique `m`-linear map
`T# : V₁ × ⋯ × Vₘ → U` satisfying `T#(v) = T(v₁ ⊗ ⋯ ⊗ vₘ)`.
-/
theorem universal_property_existsUnique_multilinearMap
    {U : Type*} [AddCommGroup U] [Module F U]
    (T : MultiFoldTensor F V →ₗ[F] U) :
    ∃! Γ : MultilinearMap (RingHom.id F) V U,
      ∀ v : ∀ k, V k, Γ v = T (pureTensor (F := F) v) := by
  refine ⟨T.compMultilinearMap (pureTensorMap (F := F) (V := V)), ?_, ?_⟩
  · intro v; rfl
  · intro Γ hΓ
    ext v
    exact hΓ v

end General

-- Zone 7: Non-Vacuity Witness (m = 3, V₁ = V₂ = V₃ = ℝ²)

/--
Non-vacuity witness matching the Markdown proof:
for `m = 3` and `V₁ = V₂ = V₃ = ℝ²` (`Fin 2 → ℝ`),
`dim ℬ(ℝ², ℝ², ℝ²) = 8 = dim (ℝ² ⊗ ℝ² ⊗ ℝ²)`, and the 3-linear map
`Γ(v₀, v₁, v₂) = (v₀)₀ (v₁)₁ (v₂)₀` induces a unique linear functional
`Γ̂ : (ℝ² ⊗ ℝ² ⊗ ℝ²) →ₗ[ℝ] ℝ` sending `e₀ ⊗ e₁ ⊗ e₀ ↦ 1` and all other seven basis tensors to `0`.
-/
theorem multiFoldTensor_witness :
    let V : Fin 3 → Type := fun _ => Fin 2 → ℝ
    Module.finrank ℝ (MultilinearMap (RingHom.id ℝ) V ℝ) = 8 ∧
    Module.finrank ℝ (MultiFoldTensor ℝ V) = 8 ∧
    ∃! L : MultiFoldTensor ℝ V →ₗ[ℝ] ℝ,
      ∀ v : ∀ _ : Fin 3, Fin 2 → ℝ,
        L (pureTensor (F := ℝ) v) = v 0 0 * v 1 1 * v 2 0 := by
  intro V
  have h1 : Module.finrank ℝ (MultilinearMap (RingHom.id ℝ) V ℝ) = 8 := by
    rw [finrank_multilinearMap]
    simp [V]
  have h2 : Module.finrank ℝ (MultiFoldTensor ℝ V) = 8 := by
    rw [finrank_multiFoldTensor]
    simp [V]
  let Γ : MultilinearMap (RingHom.id ℝ) V ℝ :=
    { toFun := fun v => v 0 0 * v 1 1 * v 2 0
      map_update_add' := by
        intro _ v r u w
        fin_cases r <;> dsimp only [V] at u w ⊢ <;>
          simp [Function.update, Pi.add_apply, Fin.ext_iff] <;> ring
      map_update_smul' := by
        intro _ v r c u
        fin_cases r <;> dsimp only [V] at u ⊢ <;>
          simp [Function.update, Pi.smul_apply, smul_eq_mul, Fin.ext_iff] <;> ring }
  exact ⟨h1, h2, universal_property_existsUnique_linearMap Γ⟩

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
