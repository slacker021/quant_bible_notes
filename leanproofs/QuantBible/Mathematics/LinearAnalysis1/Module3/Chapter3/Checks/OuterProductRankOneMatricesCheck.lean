-- Zone 1: Targeted Imports
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.OuterProductRankOneMatrices

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 3 - Matrices
# Target Audit: `rank_eq_one_iff_outer_product`
# Primary Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.OuterProductRankOneMatrices`
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks

open Matrix

-- Zone 3: Hypothesis-Sensitivity Counterexample
/--
Demonstrates that the nonvanishing hypothesis `A ≠ 0` is essential: the zero `2 × 2`
matrix over `ℚ` admits an outer-product factorization with nonzero vectors (when `c` or `d`
is zero) yet has rank `0 ≠ 1`, violating the equivalence without `A ≠ 0`.
-/
lemma outer_product_nonzero_hypothesis_sensitivity :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℚ)
      (c : Fin 2 → ℚ)
      (d : Fin 2 → ℚ),
      (∀ (j : Fin 2) (k : Fin 2), A j k = c j * d k) ∧
      A.rank ≠ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℚ := 0
  let c : Fin 2 → ℚ := ![1, 0]
  let d : Fin 2 → ℚ := 0
  refine ⟨A, c, d, ?_, ?_⟩
  · intro j k
    simp [A, d]
  · simp [A, Matrix.rank]

-- Zone 4: Poison-Pill Smoke Test
/--
Verifies that automated tactics cannot derive the negation of the target conclusion
from the theorem hypotheses.
-/
example
    {F : Type*} [Field F]
    {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F)
    (hA : A ≠ 0) :
    A.rank = 1 ↔
      ∃ (c : Fin m → F) (d : Fin n → F),
        c ≠ 0 ∧ d ≠ 0 ∧ ∀ (j : Fin m) (k : Fin n), A j k = c j * d k := by
  fail_if_success
    have : ¬ (A.rank = 1 ↔
        ∃ (c : Fin m → F) (d : Fin n → F),
          c ≠ 0 ∧ d ≠ 0 ∧ ∀ (j : Fin m) (k : Fin n), A j k = c j * d k) := by
      omega
  exact rank_eq_one_iff_outer_product A hA

-- Zone 5: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks.outer_product_nonzero_hypothesis_sensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_product_nonzero_hypothesis_sensitivity

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks
