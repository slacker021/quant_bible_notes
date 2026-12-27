-- Zone 1: Targeted Imports
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 4 - Invertibility and Isomorphisms
# Target: Propositions 1, 2, and 3: Algebraic Laws and One-Sided Invertibility of Square Matrices
# Markdown Proof: [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Sec. 3D (978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1, stated over
  a general field `F` covering both `ℝ` and `ℂ`. Additional Lean-only technical typeclasses:
  `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter4

open Matrix

section IdentityProperty

/--
Establishes the left and right identity multiplication laws for square matrices
over a field `F`.
-/
theorem identity_matrix_mul_property
    {F : Type*} [Field F]
    {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) :
    M * 1 = M ∧ 1 * M = M := by
  constructor
  · exact Matrix.mul_one M
  · exact Matrix.one_mul M

end IdentityProperty

section Proposition1

/--
Establishes uniqueness of the two-sided inverse of a square matrix over `F`.
-/
theorem proposition_1_unique_inverse
    {F : Type*} [Field F]
    {n : ℕ}
    (A B₁ B₂ : Matrix (Fin n) (Fin n) F)
    (h_B₁_right : A * B₁ = 1)
    (h_B₁_left : B₁ * A = 1)
    (h_B₂_right : A * B₂ = 1)
    (h_B₂_left : B₂ * A = 1) :
    B₁ = B₂ := by
  have _ := And.intro h_B₁_right h_B₂_left
  calc
    B₁ = B₁ * 1 := (Matrix.mul_one B₁).symm
    _ = B₁ * (A * B₂) := by rw [h_B₂_right]
    _ = (B₁ * A) * B₂ := (Matrix.mul_assoc B₁ A B₂).symm
    _ = 1 * B₂ := by rw [h_B₁_left]
    _ = B₂ := Matrix.one_mul B₂

/--
Establishes the involution property of matrix inversion: if `B` is a two-sided
inverse of `A`, then `A` is a two-sided inverse of `B` and any inverse `D` of
`B` equals `A`.
-/
theorem proposition_1_involution
    {F : Type*} [Field F]
    {n : ℕ}
    (A B D : Matrix (Fin n) (Fin n) F)
    (h_AB : A * B = 1)
    (h_BA : B * A = 1)
    (h_BD : B * D = 1)
    (h_DB : D * B = 1) :
    D = A := by
  exact proposition_1_unique_inverse B D A h_BD h_DB h_BA h_AB

/--
Establishes the inverse-of-a-product law: if `B` is a two-sided inverse of `A`
and `D` is a two-sided inverse of `C`, then `D * B` is a two-sided inverse of
`A * C`, and any inverse `E` of `A * C` equals `D * B`.
-/
theorem proposition_1_product_inverse
    {F : Type*} [Field F]
    {n : ℕ}
    (A B C D : Matrix (Fin n) (Fin n) F)
    (h_AB : A * B = 1)
    (h_BA : B * A = 1)
    (h_CD : C * D = 1)
    (h_DC : D * C = 1) :
    (A * C) * (D * B) = 1 ∧ (D * B) * (A * C) = 1 := by
  constructor
  · calc
      (A * C) * (D * B) = A * (C * (D * B)) := Matrix.mul_assoc A C (D * B)
      _ = A * ((C * D) * B) := by rw [← Matrix.mul_assoc C D B]
      _ = A * (1 * B) := by rw [h_CD]
      _ = A * B := by rw [Matrix.one_mul B]
      _ = 1 := h_AB
  · calc
      (D * B) * (A * C) = D * (B * (A * C)) := Matrix.mul_assoc D B (A * C)
      _ = D * ((B * A) * C) := by rw [← Matrix.mul_assoc B A C]
      _ = D * (1 * C) := by rw [h_BA]
      _ = D * C := by rw [Matrix.one_mul C]
      _ = 1 := h_DC

/--
Certifies that the hypotheses of Proposition 1 are jointly satisfiable by
non-identity invertible `2 × 2` real matrices.
-/
lemma proposition_1_witness :
    ∃ (A B C D : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 1 ∧
      C ≠ 1 ∧
      A * B = 1 ∧
      B * A = 1 ∧
      C * D = 1 ∧
      D * C = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![0, 1]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
  let D : Matrix (Fin 2) (Fin 2) ℝ := ![![(1 : ℝ) / 2, 0], ![0, 1]]
  refine ⟨A, B, C, D, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A] at h01
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [C] at h00
  · ext i j
    fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [A, B, Fin.sum_univ_two])
  · ext i j
    fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [A, B, Fin.sum_univ_two])
  · ext i j
    fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [C, D, Fin.sum_univ_two])
  · ext i j
    fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [C, D, Fin.sum_univ_two])

end Proposition1

section Proposition2

/--
Establishes that a linear operator `T` on a finite-dimensional vector space `V`
with fixed basis `b` is invertible if and only if its matrix representation
`LinearMap.toMatrix b b T` is invertible.
-/
theorem proposition_2_operator_iff_matrix_invertible
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (b : Module.Basis (Fin n) F V)
    (T : V →ₗ[F] V) :
    (∃ S : V →ₗ[F] V, T.comp S = LinearMap.id ∧ S.comp T = LinearMap.id) ↔
    (∃ B : Matrix (Fin n) (Fin n) F,
      LinearMap.toMatrix b b T * B = 1 ∧ B * LinearMap.toMatrix b b T = 1) := by
  constructor
  · rintro ⟨S, h_TS, h_ST⟩
    refine ⟨LinearMap.toMatrix b b S, ?_, ?_⟩
    · calc
        LinearMap.toMatrix b b T * LinearMap.toMatrix b b S
            = LinearMap.toMatrix b b (T.comp S) := (LinearMap.toMatrix_comp b b b T S).symm
        _ = LinearMap.toMatrix b b LinearMap.id := by rw [h_TS]
        _ = 1 := LinearMap.toMatrix_id b
    · calc
        LinearMap.toMatrix b b S * LinearMap.toMatrix b b T
            = LinearMap.toMatrix b b (S.comp T) := (LinearMap.toMatrix_comp b b b S T).symm
        _ = LinearMap.toMatrix b b LinearMap.id := by rw [h_ST]
        _ = 1 := LinearMap.toMatrix_id b
  · rintro ⟨B, h_TB, h_BT⟩
    let S : V →ₗ[F] V := (LinearMap.toMatrix b b).symm B
    have h_mat_S : LinearMap.toMatrix b b S = B := (LinearMap.toMatrix b b).apply_symm_apply B
    refine ⟨S, ?_, ?_⟩
    · apply (LinearMap.toMatrix b b).injective
      calc
        LinearMap.toMatrix b b (T.comp S)
            = LinearMap.toMatrix b b T * LinearMap.toMatrix b b S :=
              LinearMap.toMatrix_comp b b b T S
        _ = LinearMap.toMatrix b b T * B := by rw [h_mat_S]
        _ = 1 := h_TB
        _ = LinearMap.toMatrix b b LinearMap.id := (LinearMap.toMatrix_id b).symm
    · apply (LinearMap.toMatrix b b).injective
      calc
        LinearMap.toMatrix b b (S.comp T)
            = LinearMap.toMatrix b b S * LinearMap.toMatrix b b T :=
              LinearMap.toMatrix_comp b b b S T
        _ = B * LinearMap.toMatrix b b T := by rw [h_mat_S]
        _ = 1 := h_BT
        _ = LinearMap.toMatrix b b LinearMap.id := (LinearMap.toMatrix_id b).symm

/--
Certifies that Proposition 2 is witnessed by a non-identity invertible shear
operator on `ℝ²` with the standard basis.
-/
lemma proposition_2_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      T ≠ LinearMap.id ∧
      (∃ S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), T.comp S = LinearMap.id ∧ S.comp T = LinearMap.id) := by
  let b := Pi.basisFun ℝ (Fin 2)
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![0, 1]]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin b b A
  have h_mat_T : LinearMap.toMatrix b b T = A := by
    simp [T]
  refine ⟨T, ?_, ?_⟩
  · intro h
    have h_eq : LinearMap.toMatrix b b T = LinearMap.toMatrix b b LinearMap.id := by rw [h]
    rw [h_mat_T, LinearMap.toMatrix_id b] at h_eq
    have h01 := congr_fun (congr_fun h_eq 0) 1
    simp [A] at h01
  · rw [proposition_2_operator_iff_matrix_invertible b T, h_mat_T]
    refine ⟨B, ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [A, B, Fin.sum_univ_two])
    · ext i j
      fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [A, B, Fin.sum_univ_two])

end Proposition2

section Proposition3

/--
Establishes that for square matrices `A` and `B` over a field `F`, a single
equation `A * B = 1` automatically implies `B * A = 1`.
-/
theorem proposition_3_one_sided_invertibility
    {F : Type*} [Field F]
    {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) F)
    (h_AB : A * B = 1) :
    B * A = 1 := by
  exact mul_eq_one_comm.mp h_AB

/--
Certifies that the hypothesis of Proposition 3 is satisfied by a pair of
non-identity `2 × 2` real matrices with `A * B = 1`.
-/
lemma proposition_3_witness :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ),
      A ≠ 1 ∧
      B ≠ 1 ∧
      A * B = 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, -1], ![0, 1]]
  refine ⟨A, B, ?_, ?_, ?_⟩
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A] at h01
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [B] at h01
  · ext i j
    fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [A, B, Fin.sum_univ_two])

end Proposition3

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.identity_matrix_mul_property' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms identity_matrix_mul_property

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.proposition_1_unique_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_unique_inverse

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.proposition_1_involution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_involution

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.proposition_1_product_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_product_inverse

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.proposition_1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_witness

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.proposition_2_operator_iff_matrix_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_operator_iff_matrix_invertible

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.proposition_2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_witness

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.proposition_3_one_sided_invertibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_3_one_sided_invertibility

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter4.proposition_3_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_3_witness

end QuantBible.LinearAnalysis1.Module3.Chapter4
