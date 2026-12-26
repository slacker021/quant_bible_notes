import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.ParityDirectSumDecompositionOfRealValuedFunctions

/-!
# Audit File for:
#   QuantBible.LinearAnalysis1.Module1.Chapter3.ParityDirectSumDecompositionOfRealValuedFunctions
# Markdown Proof: [[Proof of Parity Direct-Sum Decomposition of Real-Valued Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping the oddness requirement admits a non-zero even function,
-- so `f = 0` cannot be deduced from `f ∈ evenSubspace` alone.
/--
Exhibits a non-zero even function (`x ↦ x ^ 2`) to confirm that the oddness
condition is essential for the trivial-intersection conclusion
`f ∈ evenSubspace ⊓ oddSubspace → f = 0`.
-/
lemma parity_intersection_sensitivity_counterexample :
    ∃ f : ℝ → ℝ, f ∈ evenSubspace ∧ f ≠ 0 := by
  refine ⟨fun x : ℝ => x ^ 2, ?_, ?_⟩
  · intro x
    ring
  · intro h_zero
    have h_eval : (1 : ℝ) ^ 2 = 0 := congrFun h_zero 1
    norm_num at h_eval

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ IsCompl`.
example : True := by
  fail_if_success
    (have _ : ¬ IsCompl evenSubspace oddSubspace := by aesop)
  fail_if_success
    (have _ : ¬ IsCompl evenSubspace oddSubspace := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.Checks.parity_intersection_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms parity_intersection_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module1.Chapter3.Checks
