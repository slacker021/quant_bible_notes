import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.StrictInclusionUntilStabilization
import Mathlib.Tactic.Linarith

/-!
# Audit File for: StrictInclusionUntilStabilization
# Markdown Proof: [[Proof of Strict Inclusion Until Stabilization of Null Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the premise `ker (T ^ k) ≠ ker (T ^ (k + 1))` and exhibits the zero operator
-- on `ℝ`, where `ker (T ^ 1) = ker (T ^ 2)` so strict inclusion fails.
/--
Demonstrates that removing the non-stabilization premise `ker (T ^ k) ≠ ker (T ^ (k + 1))`
admits a concrete linear operator for which `ker (T ^ 0) < ker (T ^ 1)` fails.
-/
lemma strict_inclusion_sensitivity_counterexample :
    ∃ (T : Module.End ℝ ℝ),
      ¬ (LinearMap.ker (T ^ 0) < LinearMap.ker (T ^ 1)) := by
  refine ⟨LinearMap.id, ?_⟩
  simp [pow_zero, pow_one]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V)
    (k : ℕ)
    (h_ne : LinearMap.ker (T ^ k) ≠ LinearMap.ker (T ^ (k + 1))) : True := by
  have _ := (T, k)
  have _ := h_ne
  fail_if_success
    (have _ : ¬ (LinearMap.ker (T ^ k) < LinearMap.ker (T ^ (k + 1))) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.ker (T ^ k) < LinearMap.ker (T ^ (k + 1))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.strict_inclusion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_inclusion_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
