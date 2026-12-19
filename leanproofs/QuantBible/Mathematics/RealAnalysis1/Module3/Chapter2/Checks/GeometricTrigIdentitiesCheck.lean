import Aesop
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.GeometricTrigIdentities

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.GeometricTrigIdentities
# Markdown Proof: [[Proof of Fundamental Geometric Trigonometric Identities]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Sensitivity check at the excluded point `x = π / 2`: `cos (π / 2) = 0`, so the
tangent-secant identity hypothesis `cos x ≠ 0` is strictly necessary.
-/
lemma cos_pi_div_two_eq_zero : Real.cos (Real.pi / 2) = 0 :=
  Real.cos_pi_div_two

-- Audit 2: Lightweight Poison-Pill Smoke Test

example (x : ℝ) (hcos : Real.cos x ≠ 0) : True := by
  have _ := hcos
  fail_if_success (have _ : Real.cos x = 0 := by aesop)
  fail_if_success (have _ : Real.cos (Real.pi / 2) ≠ 0 := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks.cos_pi_div_two_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cos_pi_div_two_eq_zero

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks
