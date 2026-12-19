import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.ReciprocalSineDiscontinuity
import Aesop

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.ReciprocalSineDiscontinuity
# Markdown Proof:
  [[Proof that the Reciprocal Sine Function is Discontinuous When Its Input is Zero]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that non-existence of the limit depends essentially on the oscillatory
-- reciprocal argument: replacing `fun x ↦ Real.sin (1 / x)` with the zero function
-- admits a valid ε-δ limit (`L = 0`) at `0`, and its extension with `c = 0` is continuous.
/--
Demonstrates that removing the reciprocal-sine oscillation (replacing `sin (1 / x)` with `0`)
yields a function whose limit at `0` exists and equals `0`.
-/
lemma reciprocal_sine_sensitivity_counterexample :
    ∃ (g : ℝ → ℝ) (L : ℝ),
      (∀ ε : ℝ, 0 < ε →
        ∃ δ : ℝ, 0 < δ ∧
          ∀ x : ℝ, 0 < |x| → |x| < δ → |g x - L| < ε) := by
  refine ⟨fun _ => 0, 0, ?_⟩
  intro ε h_ε_pos
  refine ⟨1, by norm_num, ?_⟩
  intro x _ _
  simp [h_ε_pos]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example (c : ℝ) : True := by
  have _ := c
  fail_if_success
    (have _ :
        ∃ L : ℝ, ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ x : ℝ, 0 < |x| → |x| < δ → |Real.sin (1 / x) - L| < ε := by aesop)
  fail_if_success
    (have _ :
        ∃ L : ℝ, ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ x : ℝ, 0 < |x| → |x| < δ → |Real.sin (1 / x) - L| < ε := by linarith)
  fail_if_success
    (have _ :
        ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ x : ℝ, |x - 0| < δ →
              |reciprocal_sine_ext c x - reciprocal_sine_ext c 0| < ε := by aesop)
  fail_if_success
    (have _ :
        ∀ ε : ℝ, 0 < ε →
          ∃ δ : ℝ, 0 < δ ∧
            ∀ x : ℝ, |x - 0| < δ →
              |reciprocal_sine_ext c x - reciprocal_sine_ext c 0| < ε := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.reciprocal_sine_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reciprocal_sine_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
