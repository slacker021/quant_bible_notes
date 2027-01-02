-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Cofactor Expansion, Classical Adjugate Identity, and Cramer's Rule
# Markdown Proof:
  [[Proof of Cofactor Expansion, Classical Adjugate Identity, and Cramers Rule]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: The scalar field `F` generalizes `ℝ` and `ℂ`.
  The matrix `A` is represented by `Matrix (Fin n) (Fin n) F`
  (and `Matrix (Fin (n + 1)) (Fin (n + 1)) F` for the cofactor expansion theorems).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open Matrix

/-- Column cofactor expansion (Laplace expansion along column `k`). -/
theorem laplace_cofactor_expansion_column {F : Type*} [CommRing F] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (k : Fin (n + 1)) :
    A.det = ∑ j : Fin (n + 1),
      (-1) ^ ((j : ℕ) + (k : ℕ)) * A j k * (A.submatrix j.succAbove k.succAbove).det := by
  exact Matrix.det_succ_column A k

/-- Row cofactor expansion (Laplace expansion along row `j`). -/
theorem laplace_cofactor_expansion_row {F : Type*} [CommRing F] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (j : Fin (n + 1)) :
    A.det = ∑ k : Fin (n + 1),
      (-1) ^ ((j : ℕ) + (k : ℕ)) * A j k * (A.submatrix j.succAbove k.succAbove).det := by
  exact Matrix.det_succ_row A j

/-- Classical adjugate identity: `A * adj(A) = det(A) • I` and `adj(A) * A = det(A) • I`. -/
theorem classical_adjugate_identity {F : Type*} [CommRing F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) :
    A * A.adjugate = A.det • (1 : Matrix (Fin n) (Fin n) F) ∧
    A.adjugate * A = A.det • (1 : Matrix (Fin n) (Fin n) F) := by
  exact ⟨Matrix.mul_adjugate A, Matrix.adjugate_mul A⟩

/-- Cramer's rule: if `det(A) ≠ 0` and `A x = b`, then `x_k = det(A_{[k ← b]}) / det(A)`. -/
theorem cramers_rule {F : Type*} [Field F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) (b x : Fin n → F)
    (hdet : A.det ≠ 0) (hsol : A.mulVec x = b) (k : Fin n) :
    x k = (A.updateCol k b).det / A.det := by
  have h1 : (A.updateCol k b).det = x k * A.det := by
    rw [← hsol]
    have hc : A.cramer (A.mulVec x) = A.det • x := by
      rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
          Matrix.smul_mulVec, Matrix.one_mulVec]
    have hck := congr_fun hc k
    rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul, mul_comm] at hck
    exact hck
  rw [h1, mul_div_cancel_right₀ _ hdet]

/-- Explicit non-vacuity witness with `n = 2`, `A = !![2, 1; 1, 3]`,
`b = ![5, 5]`, `x = ![2, 1]`. -/
theorem cofactor_adjugate_cramers_rule_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![2, 1; 1, 3]
    let b : Fin 2 → ℝ := ![5, 5]
    let x : Fin 2 → ℝ := ![2, 1]
    A.det = 5 ∧ A.det ≠ 0 ∧
    A * A.adjugate = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    A.adjugate * A = (5 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    A.mulVec x = b ∧
    x 0 = (A.updateCol 0 b).det / A.det ∧
    x 1 = (A.updateCol 1 b).det / A.det := by
  intro A b x
  have hdet : A.det = 5 := by
    simp [A, Matrix.det_fin_two]
    norm_num
  have hdet_ne : A.det ≠ 0 := by rw [hdet]; norm_num
  have hadj := classical_adjugate_identity A
  have hsol : A.mulVec x = b := by
    ext i
    fin_cases i <;> simp [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  refine ⟨hdet, hdet_ne, ?_, ?_, hsol, ?_, ?_⟩
  · simpa [hdet] using hadj.1
  · simpa [hdet] using hadj.2
  · exact cramers_rule A b x hdet_ne hsol 0
  · exact cramers_rule A b x hdet_ne hsol 1

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.laplace_cofactor_expansion_column' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplace_cofactor_expansion_column

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.laplace_cofactor_expansion_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplace_cofactor_expansion_row

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.classical_adjugate_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms classical_adjugate_identity

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.cramers_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cramers_rule

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
