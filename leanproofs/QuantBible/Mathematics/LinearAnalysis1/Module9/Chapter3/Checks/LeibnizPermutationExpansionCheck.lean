import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.LeibnizPermutationExpansion

/-!
# Audit File for: Module9.Chapter3.LeibnizPermutationExpansion
# Markdown Proof: [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant]]
# Purpose: Kernel-checked sign-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.Checks

open scoped Matrix BigOperators

-- Audit 1: Kernel-Checked Sign-Sensitivity Counterexample
-- Demonstrates that dropping `Equiv.Perm.sign σ` (using the permanent instead of the determinant)
-- disagrees with `det` at `n = 2` over `ℚ`: for `A = ![![2, 1], ![3, 4]]`,
-- `det A = 5` whereas the unsigned sum is `2 * 4 + 3 * 1 = 11 ≠ 5`.
lemma det_leibniz_sign_sensitivity_counterexample :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      A.det ≠ ∑ σ : Equiv.Perm (Fin 2), ∏ k : Fin 2, A (σ k) k := by
  refine ⟨Matrix.of ![![2, 1], ![3, 4]], ?_⟩
  have hdet : (Matrix.of ![![(2 : ℚ), 1], ![3, 4]]).det = 5 := by
    rw [Matrix.det_fin_two]
    norm_num
  rw [hdet]
  intro h
  have hperm :
      (∑ σ : Equiv.Perm (Fin 2),
        ∏ k : Fin 2, (Matrix.of ![![(2 : ℚ), 1], ![3, 4]]) (σ k) k) = 11 := by
    have h1 : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
      ext σ
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      fin_cases σ <;> decide
    rw [huniv, Finset.sum_pair h1, Fin.prod_univ_two, Fin.prod_univ_two]
    norm_num
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [CommRing F] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F) : True := by
  have _ := A
  fail_if_success
    (have _ :
        A.det ≠ ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n, A (σ k) k := by grind)
  trivial

-- Audit 3: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.Checks.det_leibniz_sign_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_leibniz_sign_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.Checks
