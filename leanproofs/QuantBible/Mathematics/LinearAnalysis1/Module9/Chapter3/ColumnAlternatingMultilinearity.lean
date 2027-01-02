-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3
# Target: Proof of Column-Alternating Multilinearity of the Matrix Determinant
# Markdown Proof: [[Proof of Column-Alternating Multilinearity of the Matrix Determinant]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed.
# Signature Fidelity Note:
  - The scalar field `F ∈ {ℝ, ℂ}` is generalized to any `[CommRing F]`.
  - A matrix with column vectors `v : Fin n → Fin n → F` is represented as `(Matrix.of v)ᵀ`
    (so that column `k` of `(Matrix.of v)ᵀ` is `v k`).
  - We construct `colDetAlt : AlternatingMap F (Fin n → F) F (Fin n)` whose underlying
    function is `fun v => Matrix.det (Matrix.of v)ᵀ`, and prove that evaluating it on the
    standard basis `fun k => Pi.single k 1` yields `1`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open scoped Matrix

variable {F : Type*} [CommRing F] {n : ℕ}

section ColumnAlternatingMultilinearity

/--
The matrix determinant viewed as an alternating `n`-linear form on the columns
`v : Fin n → Fin n → F`.
-/
def colDetAlt : AlternatingMap F (Fin n → F) F (Fin n) :=
  Matrix.detRowAlternating

/--
The column-alternating form `colDetAlt` agrees with the determinant of the matrix
whose `k`-th column is `v k`, i.e., `(Matrix.of v)ᵀ`.
-/
theorem colDetAlt_apply (v : Fin n → Fin n → F) :
    colDetAlt v = Matrix.det (Matrix.of v)ᵀ := by
  change Matrix.det (Matrix.of v) = Matrix.det (Matrix.of v)ᵀ
  exact (Matrix.det_transpose (Matrix.of v)).symm

/--
Evaluating the column determinant on the standard basis `(e₁, …, eₙ)` yields `1`.
-/
theorem colDetAlt_std_basis :
    colDetAlt (fun k : Fin n => Pi.single k (1 : F)) = 1 := by
  rw [colDetAlt_apply]
  have h_id :
      (Matrix.of (fun k : Fin n => Pi.single k (1 : F)))ᵀ = (1 : Matrix (Fin n) (Fin n) F) := by
    ext i j
    simp [Matrix.one_apply, Pi.single_apply]
  rw [h_id, Matrix.det_one]

/--
Column-alternating property: if two distinct columns `i ≠ j` coincide,
then `det (v₁ ⋯ vₙ) = 0`.
-/
theorem det_cols_eq_zero_of_eq (v : Fin n → Fin n → F) {i j : Fin n}
    (hij : i ≠ j) (hcol : v i = v j) :
    Matrix.det (Matrix.of v)ᵀ = 0 := by
  rw [← colDetAlt_apply]
  exact colDetAlt.map_eq_zero_of_eq v hcol hij

end ColumnAlternatingMultilinearity

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-vacuity witness at `n = 2` over `ℚ`:
`v₁ = ![2, 1]` and `v₂ = ![3, 4]` give `det (v₁ v₂) = 2 * 4 - 1 * 3 = 5 ≠ 0`.
-/
lemma colDetAlt_non_vacuity_witness :
    let v : Fin 2 → Fin 2 → ℚ := ![![2, 1], ![3, 4]]
    colDetAlt v = 5 ∧ colDetAlt v ≠ 0 := by
  dsimp
  rw [colDetAlt_apply]
  simp [Matrix.det_fin_two]
  norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.colDetAlt_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms colDetAlt_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.colDetAlt_std_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms colDetAlt_std_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_cols_eq_zero_of_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_cols_eq_zero_of_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.colDetAlt_non_vacuity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms colDetAlt_non_vacuity_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
