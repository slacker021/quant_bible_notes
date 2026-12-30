import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.LevyDesplanquesStrictDiagonalDominanceInvertibilityCriterion

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.LevyDesplanquesStrictDiagonalDominanceInvertibilityCriterion
# Markdown Proof: [[Proof of Levy-Desplanques Strict Diagonal Dominance Invertibility Criterion]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks

open scoped BigOperators

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that weakening strict inequality to weak diagonal dominance admits the singular
matrix `[[1, 1], [1, 1]]`, which is not injective.
-/
lemma levy_desplanques_sensitivity_counterexample :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      (∀ j : Fin 2, ∑ k ∈ Finset.univ.erase j, ‖A j k‖ ≤ ‖A j j‖) ∧
      ¬ Function.Injective A.mulVec := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![1, 1]]
  refine ⟨A, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [A]
  · intro h_inj
    have h_eq : A.mulVec ![1, -1] = A.mulVec 0 := by
      ext i
      fin_cases i <;>
        simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h_contra := congrFun (h_inj h_eq) 0
    simp at h_contra

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [NormedField F]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F)
    (h_dom : ∀ j : Fin n, ∑ k ∈ Finset.univ.erase j, ‖A j k‖ < ‖A j j‖) : True := by
  have _ := A; have _ := h_dom
  fail_if_success
    (have _ : ¬ Function.Injective A.mulVec := by aesop)
  fail_if_success
    (have _ : ¬ Function.Injective A.mulVec := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks.levy_desplanques_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms levy_desplanques_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks
