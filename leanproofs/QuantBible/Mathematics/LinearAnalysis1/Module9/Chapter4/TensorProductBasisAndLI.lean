-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Theorem: Tensor-Product Basis and Linear Independence Preservation
# Markdown Proof:
  [[Proof of Tensor-Product Basis and Linear Independence Preservation]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Following Axler's definition in the Markdown proof,
  the tensor product `V ⊗ W` is the vector space `ℬ(V', W')` of bilinear functionals
  `Module.Dual F V →ₗ[F] Module.Dual F W →ₗ[F] F`, and the elementary tensor `v ⊗ w`
  is the bilinear functional `(φ, τ) ↦ φ v * τ w`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

-- Zone 3: Definitions and Main Theorems

/--
The elementary tensor `v ⊗ w` viewed as a bilinear functional in
`ℬ(V', W') := Module.Dual F V →ₗ[F] Module.Dual F W →ₗ[F] F`,
mapping `(φ, τ) ↦ φ v * τ w`.
-/
noncomputable def tensorPair {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (v : V) (w : W) : Module.Dual F V →ₗ[F] Module.Dual F W →ₗ[F] F :=
  LinearMap.mk₂ F (fun φ τ => φ v * τ w)
    (fun φ₁ φ₂ τ => by simp [add_mul])
    (fun c φ τ => by simp [mul_assoc])
    (fun φ τ₁ τ₂ => by simp [mul_add])
    (fun c φ τ => by simp [mul_left_comm])

@[simp]
theorem tensorPair_apply {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    (v : V) (w : W) (φ : Module.Dual F V) (τ : Module.Dual F W) :
    tensorPair v w φ τ = φ v * τ w := rfl

/--
Auxiliary lemma: given a linearly independent family `e : Fin m → V` in a vector space `V`
over a field `F`, for each `r : Fin m` there exists a linear functional `φ : Module.Dual F V`
such that `φ (e j) = if j = r then 1 else 0`.
-/
private theorem exists_dual_kronecker {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {m : ℕ}
    (e : Fin m → V) (he : LinearIndependent F e) (r : Fin m) :
    ∃ φ : Module.Dual F V, ∀ j : Fin m, φ (e j) = if j = r then 1 else 0 := by
  let S : Submodule F V := Submodule.span F (Set.range e)
  obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
  let b : Module.Basis (Fin m) F S := Module.Basis.span he
  let φ : Module.Dual F V := (b.coord r).comp (Submodule.projectionOnto S T hT)
  refine ⟨φ, fun j => ?_⟩
  have hmem : e j ∈ S := Submodule.subset_span ⟨j, rfl⟩
  have hproj : Submodule.projectionOnto S T hT (e j) = ⟨e j, hmem⟩ :=
    Submodule.projectionOnto_apply_left hT ⟨e j, hmem⟩
  have hbj : b j = ⟨e j, hmem⟩ := Module.Basis.span_apply he j
  simp only [φ, LinearMap.comp_apply, hproj, ← hbj, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

/--
**Preservation of Linear Independence**:
If `e : Fin m → V` and `f : Fin n → W` are linearly independent in finite-dimensional vector
spaces `V` and `W` over `F`, then the doubly indexed family
`fun p : Fin m × Fin n => tensorPair (e p.1) (f p.2)` is linearly independent in
`V ⊗ W := ℬ(V', W')`.
-/
theorem linearIndependent_tensorPair
    {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {m n : ℕ} (e : Fin m → V) (f : Fin n → W)
    (he : LinearIndependent F e) (hf : LinearIndependent F f) :
    LinearIndependent F (fun p : Fin m × Fin n => tensorPair (F := F) (e p.1) (f p.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha p
  obtain ⟨φ, hφ⟩ := exists_dual_kronecker e he p.1
  obtain ⟨τ, hτ⟩ := exists_dual_kronecker f hf p.2
  have heval : (∑ q : Fin m × Fin n, a q • tensorPair (e q.1) (f q.2)) φ τ = 0 := by
    rw [ha]
    rfl
  rw [LinearMap.sum_apply, LinearMap.sum_apply] at heval
  simp only [LinearMap.smul_apply, smul_eq_mul, tensorPair_apply, hφ, hτ] at heval
  have hsingle :
      ∑ q : Fin m × Fin n, a q * ((if q.1 = p.1 then (1 : F) else 0) *
        (if q.2 = p.2 then 1 else 0)) = a p := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp
      by_cases h1 : q.1 = p.1
      · have h2 : q.2 ≠ p.2 := fun h2 => hqp (Prod.ext h1 h2)
        simp [h1, h2]
      · simp [h1]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  rw [hsingle] at heval
  exact heval

/--
**Tensor-Product Basis**:
If `bV` is a basis of `V` indexed by `Fin m` and `bW` is a basis of `W` indexed by `Fin n`,
then `fun p : Fin m × Fin n => tensorPair (bV p.1) (bW p.2)` is a basis of
`V ⊗ W := ℬ(V', W')`.
-/
noncomputable def basis_tensorPair
    {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {m n : ℕ} [NeZero m] [NeZero n]
    (bV : Module.Basis (Fin m) F V) (bW : Module.Basis (Fin n) F W) :
    Module.Basis (Fin m × Fin n) F (Module.Dual F V →ₗ[F] Module.Dual F W →ₗ[F] F) :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_tensorPair bV bW bV.linearIndependent bW.linearIndependent)
    (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Module.finrank_linearMap, Subspace.dual_finrank_eq,
        Module.finrank_linearMap, Subspace.dual_finrank_eq,
        Module.finrank_self, mul_one,
        Module.finrank_eq_card_basis bV, Module.finrank_eq_card_basis bW,
        Fintype.card_fin, Fintype.card_fin])

-- Zone 4: Explicit Non-Vacuity Witness
/--
Explicit non-vacuity witness with `V = ℝ²` and `W = ℝ²`:
the 4 elementary tensors of the standard basis form a linearly independent family
and a basis of `ℬ((ℝ²)', (ℝ²)')` with `dim ℬ((ℝ²)', (ℝ²)') = 4`.
-/
theorem tensor_product_basis_and_li_witness :
    let e := Pi.basisFun ℝ (Fin 2)
    LinearIndependent ℝ (fun p : Fin 2 × Fin 2 => tensorPair (F := ℝ) (e p.1) (e p.2)) ∧
      Module.finrank ℝ
        (Module.Dual ℝ (Fin 2 → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin 2 → ℝ) →ₗ[ℝ] ℝ) = 4 := by
  intro e
  refine ⟨linearIndependent_tensorPair e e e.linearIndependent e.linearIndependent, ?_⟩
  rw [Module.finrank_linearMap, Subspace.dual_finrank_eq,
    Module.finrank_linearMap, Subspace.dual_finrank_eq,
    Module.finrank_self, mul_one, Module.finrank_fin_fun]

-- Zone 5: Axiom Footprint Verification
/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.linearIndependent_tensorPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linearIndependent_tensorPair

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.basis_tensorPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms basis_tensorPair

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4.tensor_product_basis_and_li_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensor_product_basis_and_li_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
