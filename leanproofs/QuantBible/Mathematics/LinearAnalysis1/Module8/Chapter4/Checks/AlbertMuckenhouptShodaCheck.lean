import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.AlbertMuckenhouptShoda

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.AlbertMuckenhouptShoda
# Markdown Proof: [[Proof of Albert-Muckenhoupt-Shoda Commutator Characterization of Traceless Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that a matrix with nonzero trace (the 2×2 identity matrix over ℚ)
-- cannot be written as a commutator.
/--
Demonstrates that dropping the vanishing-trace hypothesis admits the 2×2 identity matrix
over `ℚ`, which is not a commutator.
-/
lemma albert_muckenhoupt_shoda_sensitivity_counterexample :
    ∃ A : Matrix (Fin 2) (Fin 2) ℚ,
      Matrix.trace A ≠ 0 ∧
      ¬ (∃ B C : Matrix (Fin 2) (Fin 2) ℚ, A = B * C - C * B) := by
  refine ⟨(1 : Matrix (Fin 2) (Fin 2) ℚ), ?_, ?_⟩
  · simp [Matrix.trace]
  · intro h_comm
    have h_tr : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 :=
      (albert_muckenhoupt_shoda_matrix (1 : Matrix (Fin 2) (Fin 2) ℚ)).1.mpr h_comm
    simp [Matrix.trace] at h_tr

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (A : Matrix (Fin 2) (Fin 2) ℚ)
    (h_tr : Matrix.trace A = 0) : True := by
  have _ := h_tr
  fail_if_success
    (have _ : ¬ (∃ B C : Matrix (Fin 2) (Fin 2) ℚ, A = B * C - C * B) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ B C : Matrix (Fin 2) (Fin 2) ℚ, A = B * C - C * B) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks.albert_muckenhoupt_shoda_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms albert_muckenhoupt_shoda_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks
