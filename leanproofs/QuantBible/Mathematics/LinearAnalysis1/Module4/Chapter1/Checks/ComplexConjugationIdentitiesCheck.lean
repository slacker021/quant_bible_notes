import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.ComplexConjugationIdentities

/-!
# Audit File: ComplexConjugationIdentities
# Markdown Proof: [[Proof of Algebraic and Modulus Identities for Complex Conjugation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Complex

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the zero-imaginary-part premise from the real-axis
fixed-point characterization admits a concrete complex number not fixed by conjugation.
-/
lemma conj_fixed_point_sensitivity_counterexample :
    ∃ z : ℂ, z.im ≠ 0 ∧ starRingEnd ℂ z ≠ z := by
  refine ⟨I, ?_, ?_⟩
  · simp
  · intro h_fix
    have h_im : (I : ℂ).im = 0 := (conj_eq_self_iff_im_eq_zero I).mp h_fix
    simp at h_im

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (w z : ℂ) : True := by
  have _ := (w, z)
  fail_if_success
    (have _ : ¬ (w + starRingEnd ℂ w = 2 * (w.re : ℂ)) := by linarith)
  fail_if_success
    (have _ : ¬ (‖w + z‖ ≤ ‖w‖ + ‖z‖) := by linarith)
  fail_if_success
    (have _ : ¬ (‖w * z‖ = ‖w‖ * ‖z‖) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.conj_fixed_point_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conj_fixed_point_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
