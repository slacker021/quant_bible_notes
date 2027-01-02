-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Elementary Row and Column Operations on Determinants
# Markdown Proof: [[Proof of Elementary Row and Column Operations on Determinants]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar ring `F` generalizes `ℝ` and `ℂ` (both are commutative rings/fields).
  Additional Lean-only technical typeclasses: `[CommRing F]`, `[Fintype n]`, `[DecidableEq n]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 5: Primary Target Theorems

/--
Part (a), column case: if two distinct columns of `A` are equal, then `A.det = 0`.
-/
theorem det_zero_of_col_eq
    {F : Type*} [CommRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F)
    {j k : n} (hjk : j ≠ k)
    (heq : A.transpose j = A.transpose k) :
    A.det = 0 := by
  rw [← Matrix.det_transpose]
  exact Matrix.det_zero_of_row_eq hjk heq

/--
Part (a), row case: if two distinct rows of `A` are equal, then `A.det = 0`.
-/
theorem det_zero_of_row_eq
    {F : Type*} [CommRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F)
    {j k : n} (hjk : j ≠ k)
    (heq : A j = A k) :
    A.det = 0 :=
  Matrix.det_zero_of_row_eq hjk heq

/--
Part (b), column case: swapping two distinct columns `j` and `k` negates the determinant.
-/
theorem det_swap_col
    {F : Type*} [CommRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F)
    {j k : n} (hjk : j ≠ k) :
    (A.submatrix id (Equiv.swap j k)).det = -A.det := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Equiv.Perm.sign_swap hjk, Matrix.det_transpose]
  simp

/--
Part (b), row case: swapping two distinct rows `j` and `k` negates the determinant.
-/
theorem det_swap_row
    {F : Type*} [CommRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F)
    {j k : n} (hjk : j ≠ k) :
    (A.submatrix (Equiv.swap j k) id).det = -A.det := by
  rw [Matrix.det_permute, Equiv.Perm.sign_swap hjk]
  simp

/--
Part (c), column case: scaling column `k` by `c` multiplies the determinant by `c`.
-/
theorem det_scale_col
    {F : Type*} [CommRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (k : n) (c : F) :
    (Matrix.updateCol A k (c • A.transpose k)).det = c * A.det := by
  rw [← Matrix.det_transpose]
  have ht : (Matrix.updateCol A k (c • A.transpose k)).transpose =
      Matrix.updateRow A.transpose k (c • A.transpose k) := by
    ext i j
    by_cases h : i = k <;> simp [Matrix.updateCol, Matrix.updateRow, Function.update, h]
  rw [ht, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, Matrix.det_transpose]

/--
Part (c), row case: scaling row `k` by `c` multiplies the determinant by `c`.
-/
theorem det_scale_row
    {F : Type*} [CommRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (k : n) (c : F) :
    (Matrix.updateRow A k (c • A k)).det = c * A.det := by
  rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

/--
Part (d): adding `c` times column `k` to column `j` (`j ≠ k`) leaves the determinant unchanged.
-/
theorem det_add_col_smul
    {F : Type*} [CommRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F) {j k : n} (hjk : j ≠ k) (c : F) :
    (Matrix.updateCol A j (A.transpose j + c • A.transpose k)).det = A.det := by
  rw [← Matrix.det_transpose]
  have ht : (Matrix.updateCol A j (A.transpose j + c • A.transpose k)).transpose =
      Matrix.updateRow A.transpose j (A.transpose j + c • A.transpose k) := by
    ext i l
    by_cases h : i = j <;> simp [Matrix.updateCol, Matrix.updateRow, Function.update, h]
  rw [ht, Matrix.det_updateRow_add_smul_self A.transpose hjk c, Matrix.det_transpose]

/--
Part (e): adding `c` times row `k` to row `j` (`j ≠ k`) leaves the determinant unchanged.
-/
theorem det_add_row_smul
    {F : Type*} [CommRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F) {j k : n} (hjk : j ≠ k) (c : F) :
    (Matrix.updateRow A j (A j + c • A k)).det = A.det :=
  Matrix.det_updateRow_add_smul_self A hjk c

/--
Column permutation scaling: permuting the columns of `A` by `σ : Equiv.Perm n` multiplies
the determinant by `Equiv.Perm.sign σ`.
-/
theorem det_permute_cols
    {F : Type*} [CommRing F]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n F) (σ : Equiv.Perm n) :
    (A.submatrix id σ).det = Equiv.Perm.sign σ • A.det := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
    Matrix.det_transpose]
  simp [Units.smul_def, zsmul_eq_mul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-vacuity witness from the Markdown proof:
`n = 2`, `A = !![1, 2; 3, 4]` with `A.det = -2`.
- Swapping columns gives determinant `2 = -A.det`.
- Scaling row `0` by `5` gives determinant `-10 = 5 * A.det`.
- Adding `2` times column `0` to column `1` gives determinant `-2 = A.det`.
- Permuting columns by `σ = Equiv.swap 0 1` gives `sign σ = -1` and
  determinant `2 = sign σ • A.det`.
-/
lemma elementary_row_and_column_ops_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (σ : Equiv.Perm (Fin 2)),
      A.det = -2 ∧
      (A.submatrix id (Equiv.swap 0 1)).det = -A.det ∧
      (Matrix.updateRow A 0 ((5 : ℝ) • A 0)).det = 5 * A.det ∧
      (Matrix.updateCol A 1 (A.transpose 1 + (2 : ℝ) • A.transpose 0)).det = A.det ∧
      Equiv.Perm.sign σ = -1 ∧
      (A.submatrix id σ).det = Equiv.Perm.sign σ • A.det := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 3, 4]
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hdet : A.det = -2 := by
    simp [A, Matrix.det_fin_two]
    norm_num
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  refine ⟨A, σ, hdet,
    det_swap_col A h01,
    det_scale_row A 0 5,
    det_add_col_smul A h10 2,
    Equiv.Perm.sign_swap h01,
    det_permute_cols A σ⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_zero_of_col_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_zero_of_col_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_zero_of_row_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_zero_of_row_eq

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_swap_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_swap_col

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_swap_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_swap_row

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_scale_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_scale_col

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_scale_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_scale_row

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_add_col_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_add_col_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_add_row_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_add_row_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_permute_cols' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_permute_cols

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.elementary_row_and_column_ops_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms elementary_row_and_column_ops_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
