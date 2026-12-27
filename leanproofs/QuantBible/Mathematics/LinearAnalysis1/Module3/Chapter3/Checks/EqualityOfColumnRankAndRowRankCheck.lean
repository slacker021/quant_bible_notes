import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.EqualityOfColumnRankAndRowRank
import Mathlib.Data.Rat.Defs

/-!
# Audit & Counterexample File
# Target: EqualityOfColumnRankAndRowRank
# Markdown Proof: [[Proof of Equality of Column Rank and Row Rank]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks

open Matrix

/--
Sensitivity check: for a nonzero matrix `A ∈ ℚ^{2, 4}`, the column rank equals the row rank,
which need not equal the number of columns `4` (since `rank(A) ≤ min(2, 4) = 2 < 4`).
-/
theorem rank_need_not_equal_num_cols :
    ∃ (A : Matrix (Fin 2) (Fin 4) ℚ),
      A ≠ 0 ∧
      Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) ≠ 4 := by
  let A : Matrix (Fin 2) (Fin 4) ℚ := ![![1, 0, 0, 0], ![0, 0, 0, 0]]
  refine ⟨A, ?_, ?_⟩
  · intro h_zero
    have h00 : A 0 0 = 0 := congrFun (congrFun h_zero 0) 0
    norm_num [A] at h00
  · have h_le :
        Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) ≤ 2 := by
      calc
        Module.finrank ℚ (Submodule.span ℚ (Set.range A.col))
          ≤ Module.finrank ℚ (Fin 2 → ℚ) := Submodule.finrank_le _
        _ = 2 := by simp
    omega

/--
Poison-pill smoke test verifying that the negation of `column_rank_eq_row_rank`
cannot be derived by routine automation.
-/
example (A : Matrix (Fin 2) (Fin 4) ℚ) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range A.col)) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range A.row)) := by
  fail_if_success
    exact absurd (column_rank_eq_row_rank A) (by decide)
  exact column_rank_eq_row_rank A

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks.rank_need_not_equal_num_cols' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_need_not_equal_num_cols

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks
