-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3, Chapter 3 - Matrices
# Target: Theorem: Equality of Column Rank and Row Rank
# Markdown Proof: [[Proof of Equality of Column Rank and Row Rank]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.129
  (Column Rank Equals Row Rank)
# Signature Fidelity Note: The Markdown statement considers scalars in `ℝ` or `ℂ` and positive
  integers `m, n ≥ 1`. In Lean 4, the scalar field is generalized to any `[Field 𝔽]`, which
  includes both `ℝ` and `ℂ`, and the result holds for all `m, n : ℕ`.
  Columns `A.col k` live in `Fin m → 𝔽` and rows `A.row j` live in `Fin n → 𝔽`, which are
  canonically linearly equivalent to `𝔽^{m, 1}` and `𝔽^{1, n}`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3

open Matrix

-- Shared ambient scalar field
variable {𝔽 : Type*} [Field 𝔽]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Identifies the column space of a matrix `A` with the range of `A.mulVecLin`.
-/
private lemma span_col_eq_range_mulVecLin
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝔽) :
    Submodule.span 𝔽 (Set.range A.col) = LinearMap.range A.mulVecLin := by
  exact (Matrix.range_mulVecLin A).symm

/--
Identifies the row space of a matrix `A` with the range of `Aᵀ.mulVecLin`.
-/
private lemma span_row_eq_range_transpose_mulVecLin
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝔽) :
    Submodule.span 𝔽 (Set.range A.row) = LinearMap.range Aᵀ.mulVecLin := by
  have h_eq : A.row = Aᵀ.col := rfl
  rw [h_eq]
  exact (Matrix.range_mulVecLin Aᵀ).symm

-- Zone 5: Primary Target Theorems
/--
Boundary case: for the zero matrix `0 ∈ 𝔽^{m, n}`, both the column rank and the row rank equal `0`.
-/
theorem column_rank_eq_row_rank_zero
    {m n : ℕ} :
    Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range (0 : Matrix (Fin m) (Fin n) 𝔽).col)) = 0 ∧
      Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range (0 : Matrix (Fin m) (Fin n) 𝔽).row)) = 0 := by
  constructor
  · rw [span_col_eq_range_mulVecLin (0 : Matrix (Fin m) (Fin n) 𝔽), Matrix.mulVecLin_zero]
    simp
  · rw [span_row_eq_range_transpose_mulVecLin (0 : Matrix (Fin m) (Fin n) 𝔽),
      Matrix.transpose_zero, Matrix.mulVecLin_zero]
    simp

/--
Equality of column rank and row rank: for any matrix `A ∈ 𝔽^{m, n}`, the dimension of its
column space equals the dimension of its row space.
-/
theorem column_rank_eq_row_rank
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝔽) :
    Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range A.col)) =
      Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range A.row)) := by
  calc
    Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range A.col))
      = A.rank := Matrix.finrank_span_range_col A
    _ = Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range A.row)) :=
      (Matrix.finrank_span_range_row A).symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy using the `2 × 4` matrix
`A = ![![4, 7, 1, 8], ![3, 5, 2, 9]]` over `ℚ`.
-/
lemma equality_of_column_rank_and_row_rank_witness :
    ∃ (A : Matrix (Fin 2) (Fin 4) ℚ),
      A ≠ 0 ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) =
        Module.finrank ℚ (Submodule.span ℚ (Set.range A.row)) := by
  let A : Matrix (Fin 2) (Fin 4) ℚ := ![![4, 7, 1, 8], ![3, 5, 2, 9]]
  refine ⟨A, ?_, column_rank_eq_row_rank A⟩
  intro h_zero
  have h00 : A 0 0 = 0 := congrFun (congrFun h_zero 0) 0
  norm_num [A] at h00

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.column_rank_eq_row_rank_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms column_rank_eq_row_rank_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.column_rank_eq_row_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms column_rank_eq_row_rank

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.equality_of_column_rank_and_row_rank_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_of_column_rank_and_row_rank_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
