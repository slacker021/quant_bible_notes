module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 3 - Matrices
# Target: Propositions 1 and 2: Columns and Rows of a Matrix Product
# Markdown Proof: [[Proof of Columns and Rows of a Matrix Product]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Chapter 3, Section 3C (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is parameterized by `[Field 𝔽]`, covering both `ℝ` and `ℂ`.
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
Establishes that for any `m`-by-`n` matrix `A` and `n`-by-`p` matrix `B` over a field `𝔽`,
and any column index `k : Fin p`, the `k`-th column of `A * B` equals `A` multiplied by
the `k`-th column of `B`. Boundary cases `m = 0`, `n = 0`, and `p = 0` are handled uniformly
by `Fin`.
-/
theorem columns_of_matrix_product
    (m n p : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (B : Matrix (Fin n) (Fin p) 𝔽)
    (k : Fin p) :
    Matrix.of (fun j (_ : Fin 1) => (A * B) j k) =
      A * Matrix.of (fun r (_ : Fin 1) => B r k) := by
  ext j c
  fin_cases c
  -- Milestone 1: Unfold the column slice of the product and matrix multiplication.
  have h_lhs :
      (Matrix.of (fun j (_ : Fin 1) => (A * B) j k)) j 0 =
        ∑ r : Fin n, A j r * B r k := by
    simp [Matrix.mul_apply]
  -- Milestone 2: Unfold the product of `A` with the `k`-th column slice of `B`.
  have h_rhs :
      (A * Matrix.of (fun r (_ : Fin 1) => B r k)) j 0 =
        ∑ r : Fin n, A j r * B r k := by
    simp [Matrix.mul_apply]
  -- Milestone 3: Equate both entries via `calc`.
  calc
    (Matrix.of (fun j (_ : Fin 1) => (A * B) j k)) j 0
        = ∑ r : Fin n, A j r * B r k := h_lhs
    _ = (A * Matrix.of (fun r (_ : Fin 1) => B r k)) j 0 := h_rhs.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `columns_of_matrix_product` are jointly satisfiable
by an explicit non-degenerate `2`-by-`2` matrix pair over `ℝ`.
-/
lemma columns_of_matrix_product_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin 2),
      A ≠ 0 ∧
      B ≠ 0 ∧
      Matrix.of (fun j (_ : Fin 1) => (A * B) j k) =
        A * Matrix.of (fun r (_ : Fin 1) => B r k) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then (0 : ℝ) else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then (0 : ℝ) else 1
  refine ⟨A, B, 0, ?_, ?_, columns_of_matrix_product 2 2 2 A B 0⟩
  · intro hA
    have h00 : A 0 0 = (0 : ℝ) := congrFun (congrFun hA 0) 0
    simp [A] at h00
  · intro hB
    have h00 : B 0 0 = (0 : ℝ) := congrFun (congrFun hB 0) 0
    simp [B] at h00

end Proposition1

section Proposition2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any `m`-by-`n` matrix `A` and `n`-by-`p` matrix `B` over a field `𝔽`,
and any row index `j : Fin m`, the `j`-th row of `A * B` equals the `j`-th row of `A`
multiplied by `B`. Boundary cases `m = 0`, `n = 0`, and `p = 0` are handled uniformly
by `Fin`.
-/
theorem rows_of_matrix_product
    (m n p : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (B : Matrix (Fin n) (Fin p) 𝔽)
    (j : Fin m) :
    Matrix.of (fun (_ : Fin 1) k => (A * B) j k) =
      Matrix.of (fun (_ : Fin 1) r => A j r) * B := by
  ext c k
  fin_cases c
  -- Milestone 1: Unfold the row slice of the product and matrix multiplication.
  have h_lhs :
      (Matrix.of (fun (_ : Fin 1) k => (A * B) j k)) 0 k =
        ∑ r : Fin n, A j r * B r k := by
    simp [Matrix.mul_apply]
  -- Milestone 2: Unfold the product of the `j`-th row slice of `A` with `B`.
  have h_rhs :
      (Matrix.of (fun (_ : Fin 1) r => A j r) * B) 0 k =
        ∑ r : Fin n, A j r * B r k := by
    simp [Matrix.mul_apply]
  -- Milestone 3: Equate both entries via `calc`.
  calc
    (Matrix.of (fun (_ : Fin 1) k => (A * B) j k)) 0 k
        = ∑ r : Fin n, A j r * B r k := h_lhs
    _ = (Matrix.of (fun (_ : Fin 1) r => A j r) * B) 0 k := h_rhs.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `rows_of_matrix_product` are jointly satisfiable
by an explicit non-degenerate `2`-by-`2` matrix pair over `ℝ`.
-/
lemma rows_of_matrix_product_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) (j : Fin 2),
      A ≠ 0 ∧
      B ≠ 0 ∧
      Matrix.of (fun (_ : Fin 1) k => (A * B) j k) =
        Matrix.of (fun (_ : Fin 1) r => A j r) * B := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then (0 : ℝ) else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 0 ∧ j = 1 then (0 : ℝ) else 1
  refine ⟨A, B, 0, ?_, ?_, rows_of_matrix_product 2 2 2 A B 0⟩
  · intro hA
    have h00 : A 0 0 = (0 : ℝ) := congrFun (congrFun hA 0) 0
    simp [A] at h00
  · intro hB
    have h00 : B 0 0 = (0 : ℝ) := congrFun (congrFun hB 0) 0
    simp [B] at h00

end Proposition2

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.columns_of_matrix_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms columns_of_matrix_product

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.columns_of_matrix_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms columns_of_matrix_product_witness

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.rows_of_matrix_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rows_of_matrix_product

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.rows_of_matrix_product_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rows_of_matrix_product_witness

end QuantBible.LinearAnalysis1.Module3.Chapter3
