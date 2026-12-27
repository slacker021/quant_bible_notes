module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
public import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.ColumnsAndRowsOfMatrixProduct
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 3 - Matrices
# Target: Propositions 1 and 2: Matrix Multiplication as Linear Combinations of Columns and Rows
# Markdown Proof: [[Proof of Matrix Multiplication as Linear Combinations of Columns and Rows]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3, Section 3C (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is parameterized by `[Field 𝔽]`, covering both `ℝ` and `ℂ`.
  Boundary cases `m = 0`, `c = 0`, and `n = 0` are handled uniformly by `Fin`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

public section

namespace QuantBible.LinearAnalysis1.Module3.Chapter3

-- Shared ambient scalar field
variable {𝔽 : Type*} [Field 𝔽]

section Proposition1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any `m`-by-`c` matrix `C` and `c`-by-`n` matrix `R` over a field `𝔽`,
and any column index `k : Fin n`, the `k`-th column of `C * R` is a linear combination of
the columns of `C` with coefficients given by the entries of column `k` of `R`.
Boundary cases `m = 0`, `c = 0`, and `n = 0` are handled uniformly by `Fin`.
-/
theorem matrix_mul_col_as_linear_comb
    (m c n : ℕ)
    (C : Matrix (Fin m) (Fin c) 𝔽)
    (R : Matrix (Fin c) (Fin n) 𝔽)
    (k : Fin n) :
    Matrix.of (fun j (_ : Fin 1) => (C * R) j k) =
      ∑ r : Fin c, R r k • Matrix.of (fun j (_ : Fin 1) => C j r) := by
  -- Step 1: Express column `k` of `C * R` as `C` times column `k` of `R`.
  have h_step1 :
      Matrix.of (fun j (_ : Fin 1) => (C * R) j k) =
        C * Matrix.of (fun r (_ : Fin 1) => R r k) :=
    columns_of_matrix_product m c n C R k
  -- Step 2: Expand `C` times column `k` of `R` as a linear combination of columns of `C`.
  have h_step2 :
      C * Matrix.of (fun r (_ : Fin 1) => R r k) =
        ∑ r : Fin c, R r k • Matrix.of (fun j (_ : Fin 1) => C j r) := by
    ext j d
    fin_cases d
    rw [Matrix.mul_apply]
    change ∑ r : Fin c, C j r * R r k =
      (∑ r : Fin c, fun j' (_ : Fin 1) => R r k * C j' r) j 0
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl (fun r _ => mul_comm _ _)
  calc
    Matrix.of (fun j (_ : Fin 1) => (C * R) j k)
        = C * Matrix.of (fun r (_ : Fin 1) => R r k) := h_step1
    _ = ∑ r : Fin c, R r k • Matrix.of (fun j (_ : Fin 1) => C j r) := h_step2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `matrix_mul_col_as_linear_comb` are jointly satisfiable
by the explicit non-degenerate `2`-by-`2` matrix pair over `ℝ` from the proof note.
-/
lemma matrix_mul_col_as_linear_comb_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2),
      C ≠ 0 ∧
      R ≠ 0 ∧
      Matrix.of (fun j (_ : Fin 1) => (C * R) j k) =
        ∑ r : Fin 2, R r k • Matrix.of (fun j (_ : Fin 1) => C j r) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then (0 : ℝ) else 1
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then (0 : ℝ) else 1
  refine ⟨C, R, 1, ?_, ?_, matrix_mul_col_as_linear_comb 2 2 2 C R 1⟩
  · intro hC
    have h00 : C 0 0 = (0 : ℝ) := congrFun (congrFun hC 0) 0
    simp [C] at h00
  · intro hR
    have h00 : R 0 0 = (0 : ℝ) := congrFun (congrFun hR 0) 0
    simp [R] at h00

end Proposition1

section Proposition2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any `m`-by-`c` matrix `C` and `c`-by-`n` matrix `R` over a field `𝔽`,
and any row index `j : Fin m`, the `j`-th row of `C * R` is a linear combination of
the rows of `R` with coefficients given by the entries of row `j` of `C`.
Boundary cases `m = 0`, `c = 0`, and `n = 0` are handled uniformly by `Fin`.
-/
theorem matrix_mul_row_as_linear_comb
    (m c n : ℕ)
    (C : Matrix (Fin m) (Fin c) 𝔽)
    (R : Matrix (Fin c) (Fin n) 𝔽)
    (j : Fin m) :
    Matrix.of (fun (_ : Fin 1) k => (C * R) j k) =
      ∑ r : Fin c, C j r • Matrix.of (fun (_ : Fin 1) k => R r k) := by
  -- Step 3: Express row `j` of `C * R` as row `j` of `C` times `R`.
  have h_step3 :
      Matrix.of (fun (_ : Fin 1) k => (C * R) j k) =
        Matrix.of (fun (_ : Fin 1) r => C j r) * R :=
    rows_of_matrix_product m c n C R j
  -- Step 4: Expand row `j` of `C` times `R` as a linear combination of rows of `R`.
  have h_step4 :
      Matrix.of (fun (_ : Fin 1) r => C j r) * R =
        ∑ r : Fin c, C j r • Matrix.of (fun (_ : Fin 1) k => R r k) := by
    ext d k
    fin_cases d
    rw [Matrix.mul_apply]
    change ∑ r : Fin c, C j r * R r k =
      (∑ r : Fin c, fun (_ : Fin 1) k' => C j r * R r k') 0 k
    simp only [Finset.sum_apply]
  calc
    Matrix.of (fun (_ : Fin 1) k => (C * R) j k)
        = Matrix.of (fun (_ : Fin 1) r => C j r) * R := h_step3
    _ = ∑ r : Fin c, C j r • Matrix.of (fun (_ : Fin 1) k => R r k) := h_step4

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `matrix_mul_row_as_linear_comb` are jointly satisfiable
by the explicit non-degenerate `2`-by-`2` matrix pair over `ℝ` from the proof note.
-/
lemma matrix_mul_row_as_linear_comb_witness :
    ∃ (C : Matrix (Fin 2) (Fin 2) ℝ) (R : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2),
      C ≠ 0 ∧
      R ≠ 0 ∧
      Matrix.of (fun (_ : Fin 1) k => (C * R) j k) =
        ∑ r : Fin 2, C j r • Matrix.of (fun (_ : Fin 1) k => R r k) := by
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then (0 : ℝ) else 1
  let R : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then (0 : ℝ) else 1
  refine ⟨C, R, 1, ?_, ?_, matrix_mul_row_as_linear_comb 2 2 2 C R 1⟩
  · intro hC
    have h00 : C 0 0 = (0 : ℝ) := congrFun (congrFun hC 0) 0
    simp [C] at h00
  · intro hR
    have h00 : R 0 0 = (0 : ℝ) := congrFun (congrFun hR 0) 0
    simp [R] at h00

end Proposition2

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.matrix_mul_col_as_linear_comb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_col_as_linear_comb

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.matrix_mul_col_as_linear_comb_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_col_as_linear_comb_witness

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.matrix_mul_row_as_linear_comb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_row_as_linear_comb

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.matrix_mul_row_as_linear_comb_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_row_as_linear_comb_witness

end QuantBible.LinearAnalysis1.Module3.Chapter3
