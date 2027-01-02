/-
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Target: Theorem: Change-of-Basis Congruence Formula for Bilinear Forms
# Markdown Proof: [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Chapter 9, Section 9A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` or `ℂ` to any `Field 𝔽`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 1: Targeted Imports
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1

open Matrix

-- Zone 5: Primary Target Theorem
/--
Establishes the change-of-basis congruence formula for bilinear forms.

Given two bases `e` and `f` of a finite-dimensional vector space `V` indexed by `Fin n`
and a bilinear form `β` on `V`, if
- `A` is the matrix of `β` with respect to `e`,
- `B` is the matrix of `β` with respect to `f`, and
- `C` is the change-of-basis matrix of `id : V →ₗ[𝔽] V` from `e` to `f`,

then `A = Cᵀ * B * C`.
-/
theorem change_of_basis_congruence_formula
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {n : ℕ}
    (e f : Module.Basis (Fin n) 𝔽 V)
    (β : LinearMap.BilinForm 𝔽 V)
    (A B C : Matrix (Fin n) (Fin n) 𝔽)
    (hA : A = LinearMap.BilinForm.toMatrix e β)
    (hB : B = LinearMap.BilinForm.toMatrix f β)
    (hC : C = LinearMap.toMatrix e f (LinearMap.id : V →ₗ[𝔽] V)) :
    A = Cᵀ * B * C := by
  -- Step 1: Construct the unique linear operator `T` mapping `f k ↦ e k`.
  let T : V →ₗ[𝔽] V := f.constr 𝔽 e
  have hT_apply : ∀ k : Fin n, T (f k) = e k := by
    intro k
    exact f.constr_basis 𝔽 e k
  -- Step 2: Show that the matrix of `T` with respect to `f` equals `C`.
  have hT_mat : LinearMap.toMatrix f f T = C := by
    ext m k
    rw [hC, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, hT_apply k]
    rfl
  -- Step 3: Define the composed bilinear forms `α(u, v) = β(u, T v)` and `ρ(u, v) = β(T u, T v)`.
  let α : LinearMap.BilinForm 𝔽 V := β.compRight T
  let ρ : LinearMap.BilinForm 𝔽 V := α.compLeft T
  -- Step 4: Identify `A` with the matrix of `ρ` with respect to `f`.
  have hρ_mat : LinearMap.BilinForm.toMatrix f ρ = A := by
    ext j k
    rw [hA, LinearMap.BilinForm.toMatrix_apply, LinearMap.BilinForm.toMatrix_apply]
    change β (T (f j)) (T (f k)) = β (e j) (e k)
    rw [hT_apply j, hT_apply k]
  -- Step 5: Compute the matrix of `ρ` directly in terms of `T`, `B`, and `C`.
  have h_comp : LinearMap.BilinForm.toMatrix f ρ =
      (LinearMap.toMatrix f f T)ᵀ * LinearMap.BilinForm.toMatrix f β *
        LinearMap.toMatrix f f T := by
    ext j k
    rw [LinearMap.BilinForm.toMatrix_apply]
    change β (T (f j)) (T (f k)) = _
    have hTj : T (f j) = ∑ p : Fin n, (LinearMap.toMatrix f f T p j) • f p := by
      simp [LinearMap.toMatrix_apply]
    have hTk : T (f k) = ∑ q : Fin n, (LinearMap.toMatrix f f T q k) • f q := by
      simp [LinearMap.toMatrix_apply]
    rw [hTj, hTk]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  calc
    A = LinearMap.BilinForm.toMatrix f ρ := hρ_mat.symm
    _ = (LinearMap.toMatrix f f T)ᵀ * LinearMap.BilinForm.toMatrix f β *
          LinearMap.toMatrix f f T := h_comp
    _ = Cᵀ * B * C := by rw [hT_mat, hB]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `change_of_basis_congruence_formula` are jointly satisfiable
over `ℝ²` with `f = ((1, 0), (0, 1))`, `e = ((1, 1), (0, 1))`, and
`β(x, y) = x₀ y₀ + 2 x₁ y₁`, yielding `B = ![![1, 0], ![0, 2]]`,
`C = ![![1, 0], ![1, 1]]`, and `A = ![![3, 2], ![2, 2]] = Cᵀ * B * C`.
-/
lemma change_of_basis_congruence_formula_witness :
    ∃ (e f : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ))
      (β : LinearMap.BilinForm ℝ (Fin 2 → ℝ))
      (A B C : Matrix (Fin 2) (Fin 2) ℝ),
      A = LinearMap.BilinForm.toMatrix e β ∧
      B = LinearMap.BilinForm.toMatrix f β ∧
      C = LinearMap.toMatrix e f (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ∧
      A = Cᵀ * B * C ∧
      A ≠ B ∧
      C ≠ 1 := by
  let f : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
  have hM_det : M.det = 1 := by
    rw [Matrix.det_fin_two]
    norm_num [M]
  have hM_inv : IsUnit M.det := by
    rw [hM_det]
    exact isUnit_one
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin f f M
  let Tinv : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin f f M⁻¹
  let e : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) :=
    f.map (LinearEquiv.ofLinearMap T Tinv
      (by
        have h : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM_inv
        change Matrix.toLin f f M ∘ₗ Matrix.toLin f f M⁻¹ = LinearMap.id
        rw [← Matrix.toLin_mul f f f, h, Matrix.toLin_one])
      (by
        have h : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hM_inv
        change Matrix.toLin f f M⁻¹ ∘ₗ Matrix.toLin f f M = LinearMap.id
        rw [← Matrix.toLin_mul f f f, h, Matrix.toLin_one]))
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 2]]
  let β : LinearMap.BilinForm ℝ (Fin 2 → ℝ) := Matrix.toBilin f B
  let C : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix e f (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
  let A : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.BilinForm.toMatrix e β
  have hB : B = LinearMap.BilinForm.toMatrix f β := by
    simp [β]
  have hC_eq : C = M := by
    ext i j
    dsimp [C, e]
    rw [LinearMap.toMatrix_apply, LinearMap.id_apply, Module.Basis.map_apply]
    change f.repr (T (f j)) i = M i j
    rw [← LinearMap.toMatrix_apply f f T i j]
    simp [T]
  have h_cong : A = Cᵀ * B * C :=
    change_of_basis_congruence_formula e f β A B C rfl hB rfl
  have hC_ne : C ≠ 1 := by
    intro h
    have h10 : C 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 := congrFun (congrFun h 1) 0
    rw [hC_eq] at h10
    norm_num [M] at h10
  have hA_ne_B : A ≠ B := by
    intro h
    have h00 : A 0 0 = B 0 0 := congrFun (congrFun h 0) 0
    rw [h_cong, hC_eq] at h00
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply] at h00
    norm_num [M, B] at h00
  exact ⟨e, f, β, A, B, C, rfl, hB, rfl, h_cong, hA_ne_B, hC_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.change_of_basis_congruence_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms change_of_basis_congruence_formula

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.change_of_basis_congruence_formula_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms change_of_basis_congruence_formula_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1
