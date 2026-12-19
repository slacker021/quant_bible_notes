import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ThalesTheorem

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ThalesTheorem
# Markdown Proof: [[Proof of Thales' Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the parallelism premise `E - D = lam • (C - B)` from
`thales_theorem_ratio` admits a configuration on linearly independent rays with
unequal ratios `‖D - A‖ / ‖B - A‖ ≠ ‖E - A‖ / ‖C - A‖`.
-/
lemma thales_nonparallel_counterexample :
    ∃ (A B C D E : ℝ × ℝ) (t s : ℝ),
      LinearIndependent ℝ ![B - A, C - A] ∧
      D = A + t • (B - A) ∧
      E = A + s • (C - A) ∧
      t ≠ s := by
  refine ⟨(0, 0), (1, 0), (0, 1), (2, 0), (0, 3), 2, 3, ?_, ?_, ?_, by norm_num⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hg1 := congrArg Prod.fst hg
    have hg2 := congrArg Prod.snd hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero,
      Prod.snd_zero, smul_eq_mul, sub_zero, mul_one, mul_zero, add_zero, zero_add] at hg1 hg2
    fin_cases i
    · exact hg1
    · exact hg2
  · ext <;> norm_num
  · ext <;> norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B C D E : V)
    (t s lam : ℝ)
    (h_indep : LinearIndependent ℝ ![B - A, C - A])
    (h_D : D = A + t • (B - A))
    (h_E : E = A + s • (C - A))
    (h_par : E - D = lam • (C - B)) : True := by
  have _ := h_indep
  have _ := h_D
  have _ := h_E
  have _ := h_par
  fail_if_success (have _ : t ≠ s := by aesop)
  fail_if_success (have _ : t ≠ s := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.thales_nonparallel_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms thales_nonparallel_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
