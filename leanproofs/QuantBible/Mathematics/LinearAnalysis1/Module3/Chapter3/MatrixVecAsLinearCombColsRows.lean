module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 3 - Matrices
# Target: Propositions 1 and 2: Matrix-Vector Products as Linear Combinations of Columns and Rows
# Markdown Proof: [[Proof of Matrix-Vector Products as Linear Combinations of Columns and Rows]]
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
Establishes that for any `m`-by-`n` matrix `A` and `n`-by-`1` column matrix `b` over a field `𝔽`,
the matrix-vector product `A * b` equals the linear combination of the columns of `A` with scalar
coefficients `b r 0`. Boundary cases `m = 0` and `n = 0` are handled uniformly by `Fin`.
-/
theorem matrix_vec_as_linear_comb_cols
    (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (b : Matrix (Fin n) (Fin 1) 𝔽) :
    A * b =
      ∑ r : Fin n, b r 0 • Matrix.of (fun k (_ : Fin 1) => A k r) := by
  ext k c
  fin_cases c
  -- Milestone 1: Unfold the matrix-vector product entry.
  have h_lhs :
      (A * b) k 0 = ∑ r : Fin n, A k r * b r 0 := by
    simp [Matrix.mul_apply]
  -- Milestone 2: Unfold the linear combination of column slices and commute multiplication.
  have h_rhs :
      (∑ r : Fin n, b r 0 • Matrix.of (fun k (_ : Fin 1) => A k r)) k 0 =
        ∑ r : Fin n, A k r * b r 0 := by
    change (∑ r : Fin n, fun k (_ : Fin 1) => b r 0 * A k r) k 0 = _
    simp [Finset.sum_apply, mul_comm]
  -- Milestone 3: Equate both entries via `calc`.
  calc
    (A * b) k 0
        = ∑ r : Fin n, A k r * b r 0 := h_lhs
    _ = (∑ r : Fin n, b r 0 • Matrix.of (fun k (_ : Fin 1) => A k r)) k 0 := h_rhs.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `matrix_vec_as_linear_comb_cols` are jointly satisfiable
by an explicit non-degenerate `2`-by-`2` matrix and `2`-by-`1` column vector over `ℝ`.
-/
lemma matrix_vec_as_linear_comb_cols_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Matrix (Fin 2) (Fin 1) ℝ),
      A ≠ 0 ∧
      b ≠ 0 ∧
      A * b =
        ∑ r : Fin 2, b r 0 • Matrix.of (fun k (_ : Fin 1) => A k r) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then (0 : ℝ) else 1
  let b : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun _ _ => (1 : ℝ)
  refine ⟨A, b, ?_, ?_, matrix_vec_as_linear_comb_cols 2 2 A b⟩
  · intro hA
    have h00 : A 0 0 = (0 : ℝ) := congrFun (congrFun hA 0) 0
    simp [A] at h00
  · intro hb
    have h00 : b 0 0 = (0 : ℝ) := congrFun (congrFun hb 0) 0
    simp [b] at h00

end Proposition1

section Proposition2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any `1`-by-`n` row matrix `a` and `n`-by-`p` matrix `B` over a field `𝔽`,
the product `a * B` equals the linear combination of the rows of `B` with scalar coefficients
`a 0 r`. Boundary cases `p = 0` and `n = 0` are handled uniformly by `Fin`.
-/
theorem row_vec_matrix_as_linear_comb_rows
    (n p : ℕ)
    (a : Matrix (Fin 1) (Fin n) 𝔽)
    (B : Matrix (Fin n) (Fin p) 𝔽) :
    a * B =
      ∑ r : Fin n, a 0 r • Matrix.of (fun (_ : Fin 1) k => B r k) := by
  ext c k
  fin_cases c
  -- Milestone 1: Unfold the row-vector-matrix product entry.
  have h_lhs :
      (a * B) 0 k = ∑ r : Fin n, a 0 r * B r k := by
    simp [Matrix.mul_apply]
  -- Milestone 2: Unfold the linear combination of row slices.
  have h_rhs :
      (∑ r : Fin n, a 0 r • Matrix.of (fun (_ : Fin 1) k => B r k)) 0 k =
        ∑ r : Fin n, a 0 r * B r k := by
    change (∑ r : Fin n, fun (_ : Fin 1) k => a 0 r * B r k) 0 k = _
    simp [Finset.sum_apply]
  -- Milestone 3: Equate both entries via `calc`.
  calc
    (a * B) 0 k
        = ∑ r : Fin n, a 0 r * B r k := h_lhs
    _ = (∑ r : Fin n, a 0 r • Matrix.of (fun (_ : Fin 1) k => B r k)) 0 k := h_rhs.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `row_vec_matrix_as_linear_comb_rows` are jointly satisfiable
by an explicit non-degenerate `1`-by-`2` row vector and `2`-by-`2` matrix over `ℝ`.
-/
lemma row_vec_matrix_as_linear_comb_rows_witness :
    ∃ (a : Matrix (Fin 1) (Fin 2) ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ),
      a ≠ 0 ∧
      B ≠ 0 ∧
      a * B =
        ∑ r : Fin 2, a 0 r • Matrix.of (fun (_ : Fin 1) k => B r k) := by
  let a : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ _ => (1 : ℝ)
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j => if i = 1 ∧ j = 0 then (0 : ℝ) else 1
  refine ⟨a, B, ?_, ?_, row_vec_matrix_as_linear_comb_rows 2 2 a B⟩
  · intro ha
    have h00 : a 0 0 = (0 : ℝ) := congrFun (congrFun ha 0) 0
    simp [a] at h00
  · intro hB
    have h00 : B 0 0 = (0 : ℝ) := congrFun (congrFun hB 0) 0
    simp [B] at h00

end Proposition2

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.matrix_vec_as_linear_comb_cols' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_vec_as_linear_comb_cols

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.matrix_vec_as_linear_comb_cols_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_vec_as_linear_comb_cols_witness

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.row_vec_matrix_as_linear_comb_rows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms row_vec_matrix_as_linear_comb_rows

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.row_vec_matrix_as_linear_comb_rows_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms row_vec_matrix_as_linear_comb_rows_witness

end QuantBible.LinearAnalysis1.Module3.Chapter3
