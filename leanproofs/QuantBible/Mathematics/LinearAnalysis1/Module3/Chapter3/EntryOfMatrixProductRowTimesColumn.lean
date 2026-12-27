-- Zone 1: Targeted Imports
import Mathlib.Data.Matrix.Basic

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 3 - Matrices
# Target: Proposition: Entry of a Matrix Product as Row-Times-Column
# Markdown Proof: [[Proof of Entry of a Matrix Product as Row-Times-Column]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3,
  Section 3C (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from ℝ and ℂ to any `[Semiring F]`, and matrices are
  represented with 0-indexed `Fin m`, `Fin n`, `Fin p` index sets corresponding to
  `{1, ..., m}`, `{1, ..., n}`, and `{1, ..., p}`.
  Additional Lean-only technical typeclasses: `[Semiring F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3

open Matrix

-- Zone 5: Primary Target Theorem
/--
Establishes that for any `m × n` matrix `A` and `n × p` matrix `B` over a semiring `F`,
the `(j, k)`-entry of `A * B` equals the sole `(0, 0)`-entry of the `1 × 1` matrix product
of the `j`-th row slice of `A` and the `k`-th column slice of `B`.
This identity holds uniformly for all nonnegative dimensions `m`, `n`, and `p`, including
the boundary cases `m = 0`, `p = 0`, and `n = 0`.
-/
theorem entry_of_matrix_product_eq_row_mul_col
    {F : Type*} [Semiring F]
    {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) F)
    (B : Matrix (Fin n) (Fin p) F)
    (j : Fin m)
    (k : Fin p) :
    (A * B) j k =
      ((Matrix.of (fun (_ : Fin 1) (r : Fin n) => A j r)) *
        (Matrix.of (fun (r : Fin n) (_ : Fin 1) => B r k))) 0 0 := by
  -- Milestone 1: Expand the `(j, k)`-entry of `A * B` via the definition of matrix multiplication.
  have h_lhs : (A * B) j k = ∑ r : Fin n, A j r * B r k := by
    rw [Matrix.mul_apply]
  -- Milestone 2: Expand the `(0, 0)`-entry of the row-times-column `1 × 1` product.
  have h_rhs :
      ((Matrix.of (fun (_ : Fin 1) (r : Fin n) => A j r)) *
        (Matrix.of (fun (r : Fin n) (_ : Fin 1) => B r k))) 0 0 =
      ∑ r : Fin n, A j r * B r k := by
    rw [Matrix.mul_apply]
    rfl
  -- Milestone 3: Compare both expansions directly.
  calc
    (A * B) j k = ∑ r : Fin n, A j r * B r k := h_lhs
    _ = ((Matrix.of (fun (_ : Fin 1) (r : Fin n) => A j r)) *
          (Matrix.of (fun (r : Fin n) (_ : Fin 1) => B r k))) 0 0 := h_rhs.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `entry_of_matrix_product_eq_row_mul_col` are jointly
satisfiable by an explicit non-degenerate `2 × 2` witness over `ℕ` (matching the
`2 × 2` witness `A = [[1, 1], [0, 1]]`, `B = [[1, 0], [1, 1]]` at index `(0, 0)`).
-/
lemma entry_of_matrix_product_eq_row_mul_col_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℕ)
      (B : Matrix (Fin 2) (Fin 2) ℕ)
      (j k : Fin 2),
      A ≠ 0 ∧ B ≠ 0 ∧
      (A * B) j k =
        ((Matrix.of (fun (_ : Fin 1) (r : Fin 2) => A j r)) *
          (Matrix.of (fun (r : Fin 2) (_ : Fin 1) => B r k))) 0 0 ∧
      (A * B) j k = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 1], ![0, 1]]
  let B : Matrix (Fin 2) (Fin 2) ℕ := ![![1, 0], ![1, 1]]
  refine ⟨A, B, 0, 0, ?_, ?_, ?_, ?_⟩
  · intro hA
    have h00 : A 0 0 = 0 := by rw [hA]; rfl
    simp [A] at h00
  · intro hB
    have h00 : B 0 0 = 0 := by rw [hB]; rfl
    simp [B] at h00
  · exact entry_of_matrix_product_eq_row_mul_col A B 0 0
  · decide

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.entry_of_matrix_product_eq_row_mul_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms entry_of_matrix_product_eq_row_mul_col

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.entry_of_matrix_product_eq_row_mul_col_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms entry_of_matrix_product_eq_row_mul_col_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
