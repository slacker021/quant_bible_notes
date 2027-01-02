-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Target: Theorem: Diagonalization of Quadratic Forms
# Markdown Proof: [[Proof of Diagonalization of Quadratic Forms]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., Chapter 10
# Signature Fidelity Note: Part (a) is formalized for any field `F` with
  `Invertible (2 : F)` (which covers both `ℝ` and `ℂ`), using Mathlib's
  `LinearMap.BilinForm.exists_orthogonal_basis` on the symmetrization of the
  underlying bilinear form. Part (b) is formalized for any finite-dimensional
  real inner product space `V` using Mathlib's real spectral theorem
  (`LinearMap.IsSymmetric.eigenvectorBasis`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1

open scoped BigOperators RealInnerProductSpace

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; uses Mathlib's `LinearMap.BilinForm`, `Basis`, and `OrthonormalBasis` directly.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Symmetrization of a bilinear form `β`: `ρ u v = (2⁻¹ : F) * (β u v + β v u)`.
-/
private def symmetrizeBilin {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (β : LinearMap.BilinForm F V) : LinearMap.BilinForm F V :=
  (2⁻¹ : F) • (β + β.flip)

private lemma symmetrizeBilin_apply {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (β : LinearMap.BilinForm F V) (u v : V) :
    symmetrizeBilin β u v = (2⁻¹ : F) * (β u v + β v u) := by
  simp only [symmetrizeBilin, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
  rfl

private lemma symmetrizeBilin_isSymm {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (β : LinearMap.BilinForm F V) : LinearMap.IsSymm (symmetrizeBilin β) := by
  refine ⟨fun u v => ?_⟩
  simp only [symmetrizeBilin_apply, add_comm, RingHom.id_apply]

private lemma symmetrizeBilin_diag {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] (β : LinearMap.BilinForm F V) (v : V) :
    symmetrizeBilin β v v = β v v := by
  rw [symmetrizeBilin_apply, ← two_mul, ← mul_assoc]
  have h2 : (2⁻¹ : F) * 2 = 1 := inv_mul_cancel₀ (Invertible.ne_zero (2 : F))
  rw [h2, one_mul]

/--
If a bilinear form `ρ` satisfies `ρ (e j) (e k) = 0` for `j ≠ k`, then
`ρ (∑ j, x j • e j) (∑ k, x k • e k) = ∑ j, ρ (e j) (e j) * (x j)^2`.
-/
private lemma diag_eval_of_orthogonal {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    {n : ℕ} (ρ : LinearMap.BilinForm F V) (e : Fin n → V)
    (horth : ∀ j k : Fin n, j ≠ k → ρ (e j) (e k) = 0)
    (x : Fin n → F) :
    ρ (∑ j : Fin n, x j • e j) (∑ k : Fin n, x k • e k) =
      ∑ j : Fin n, ρ (e j) (e j) * (x j) ^ 2 := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul, map_sum, LinearMap.sum_apply, Finset.mul_sum]
  have hterm : ∀ j ∈ Finset.univ,
      x k * ρ (x j • e j) (e k) =
        if j = k then ρ (e k) (e k) * (x k) ^ 2 else 0 := by
    intro j _
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      ring
    · simp only [hjk, ↓reduceIte, horth j k hjk, mul_zero]
  calc
    ∑ j : Fin n, x k * ρ (x j • e j) (e k)
        = ∑ j : Fin n, if j = k then ρ (e k) (e k) * (x k) ^ 2 else 0 :=
          Finset.sum_congr rfl hterm
    _ = ρ (e k) (e k) * (x k) ^ 2 := by simp

-- Zone 5: Primary Target Theorems
/--
**Part (a): Diagonalization of Quadratic Forms over `F` (`2 ≠ 0`).**
For any finite-dimensional vector space `V` of dimension `n` over a field `F`
with `Invertible (2 : F)` and any quadratic form `q : V → F`, there exist a basis
`e : Module.Basis (Fin n) F V` and scalars `lam : Fin n → F` such that
`q (∑ j, x j • e j) = ∑ j, lam j * (x j)^2` for all `x : Fin n → F`.
-/
theorem diagonalization_of_quadratic_forms_part_a
    {F V : Type*} [Field F] [Invertible (2 : F)]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (q : V → F)
    (hq : ∃ β : LinearMap.BilinForm F V, ∀ v : V, q v = β v v) :
    ∃ (e : Module.Basis (Fin (Module.finrank F V)) F V)
      (lam : Fin (Module.finrank F V) → F),
      ∀ x : Fin (Module.finrank F V) → F,
        q (∑ j, x j • e j) = ∑ j, lam j * (x j) ^ 2 := by
  rcases hq with ⟨β, hqβ⟩
  let ρ : LinearMap.BilinForm F V := symmetrizeBilin β
  have hsymm : LinearMap.IsSymm ρ := symmetrizeBilin_isSymm β
  have hqρ : ∀ v : V, q v = ρ v v := fun v => by
    rw [hqβ v, symmetrizeBilin_diag β v]
  obtain ⟨e, he_orth⟩ := ρ.exists_orthogonal_basis hsymm
  let lam : Fin (Module.finrank F V) → F := fun j => ρ (e j) (e j)
  refine ⟨e, lam, fun x => ?_⟩
  rw [hqρ]
  exact diag_eval_of_orthogonal ρ e (fun j k hjk => he_orth hjk) x

/--
**Part (b): Orthonormal Diagonalization of Quadratic Forms on a Real Inner Product Space.**
For any finite-dimensional real inner product space `V` of dimension `n` and any
quadratic form `q : V → ℝ`, there exist an orthonormal basis
`e : OrthonormalBasis (Fin n) ℝ V` and scalars `lam : Fin n → ℝ` such that
`q (∑ j, x j • e j) = ∑ j, lam j * (x j)^2` for all `x : Fin n → ℝ`.
-/
theorem diagonalization_of_quadratic_forms_part_b
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (q : V → ℝ)
    (hq : ∃ β : LinearMap.BilinForm ℝ V, ∀ v : V, q v = β v v) :
    ∃ (e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V)
      (lam : Fin (Module.finrank ℝ V) → ℝ),
      ∀ x : Fin (Module.finrank ℝ V) → ℝ,
        q (∑ j, x j • e j) = ∑ j, lam j * (x j) ^ 2 := by
  rcases hq with ⟨β, hqβ⟩
  let ρ : LinearMap.BilinForm ℝ V := symmetrizeBilin β
  have hsymm : LinearMap.IsSymm ρ := symmetrizeBilin_isSymm β
  have hqρ : ∀ v : V, q v = ρ v v := fun v => by
    rw [hqβ v, symmetrizeBilin_diag β v]
  -- Directly define `T : V →ₗ[ℝ] V` using the Riesz representation isomorphism
  let toDual : V ≃ₗᵢ[ℝ] StrongDual ℝ V := InnerProductSpace.toDual ℝ V
  let T : V →ₗ[ℝ] V :=
    { toFun := fun u => toDual.symm (LinearMap.toContinuousLinearMap (ρ u))
      map_add' := fun u₁ u₂ => by
        apply toDual.injective
        ext v
        simp [map_add]
      map_smul' := fun c u => by
        apply toDual.injective
        ext v
        simp [map_smul] }
  have hT_inner : ∀ u v : V, ⟪T u, v⟫ = ρ u v := by
    intro u v
    have h := LinearIsometryEquiv.apply_symm_apply toDual (LinearMap.toContinuousLinearMap (ρ u))
    have hv := congrArg (fun f : StrongDual ℝ V => f v) h
    exact hv
  have hT_symm : T.IsSymmetric := by
    intro u v
    rw [hT_inner u v, real_inner_comm, hT_inner v u]
    exact hsymm.eq u v
  let e : OrthonormalBasis (Fin (Module.finrank ℝ V)) ℝ V :=
    hT_symm.eigenvectorBasis rfl
  let lam : Fin (Module.finrank ℝ V) → ℝ := fun j => ρ (e j) (e j)
  have horth : ∀ j k : Fin (Module.finrank ℝ V), j ≠ k → ρ (e j) (e k) = 0 := by
    intro j k hjk
    rw [← hT_inner (e j) (e k), hT_symm.apply_eigenvectorBasis rfl j,
      real_inner_smul_left, e.orthonormal.inner_eq_zero hjk, mul_zero]
  refine ⟨e, lam, fun x => ?_⟩
  rw [hqρ]
  exact diag_eval_of_orthogonal ρ e horth x

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit witness on `V = EuclideanSpace ℝ (Fin 2)` with `q₀(x) = 2 * x 0 * x 1`.
The orthonormal basis `e₀ = (1/√2, 1/√2)`, `e₁ = (1/√2, -1/√2)` satisfies
`q₀(c₀ • e₀ + c₁ • e₁) = c₀² - c₁²` with eigenvalues `λ₀ = 1` and `λ₁ = -1`.
-/
lemma diagonalization_of_quadratic_forms_witness :
    let q₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => 2 * x 0 * x 1
    let s : ℝ := (Real.sqrt 2)⁻¹
    let e₀ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, s]
    let e₁ : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![s, -s]
    (∀ c₀ c₁ : ℝ, q₀ (c₀ • e₀ + c₁ • e₁) = (1 : ℝ) * c₀ ^ 2 + (-1 : ℝ) * c₁ ^ 2) ∧
      (⟪e₀, e₀⟫ = 1 ∧ ⟪e₁, e₁⟫ = 1 ∧ ⟪e₀, e₁⟫ = 0) := by
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  constructor
  · intro c₀ c₁
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      2 * (c₀ * (Real.sqrt 2)⁻¹ + c₁ * (Real.sqrt 2)⁻¹) *
            (c₀ * (Real.sqrt 2)⁻¹ + c₁ * -(Real.sqrt 2)⁻¹)
          = 2 * ((Real.sqrt 2)⁻¹) ^ 2 * (c₀ ^ 2 - c₁ ^ 2) := by ring
      _ = 2 * (2 : ℝ)⁻¹ * (c₀ ^ 2 - c₁ ^ 2) := by rw [hs2]
      _ = 1 * c₀ ^ 2 + (-1) * c₁ ^ 2 := by ring
  · refine ⟨?_, ?_, ?_⟩
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      change (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1
      nlinarith [hs2]
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      change (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (-(Real.sqrt 2)⁻¹) * (-(Real.sqrt 2)⁻¹) = 1
      nlinarith [hs2]
    · simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
      change (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ + (-(Real.sqrt 2)⁻¹) * (Real.sqrt 2)⁻¹ = 0
      ring

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.diagonalization_of_quadratic_forms_part_a' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonalization_of_quadratic_forms_part_a

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.diagonalization_of_quadratic_forms_part_b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonalization_of_quadratic_forms_part_b

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.diagonalization_of_quadratic_forms_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonalization_of_quadratic_forms_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1
