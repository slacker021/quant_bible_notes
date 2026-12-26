import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.BernsteinBasisPolynomials

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module2.Chapter3.BernsteinBasisPolynomials
# Markdown Proof: [[Proof of the Bernstein Basis of Polynomial Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that in positive characteristic (ZMod 2), the normalized Bernstein
-- polynomial B_{1,2} = 2 * x * (1 - x) collapses to 0, breaking linear independence.
/--
Demonstrates that removing the `[CharZero F]` hypothesis allows a finite field
of characteristic 2 in which `bernsteinPoly (ZMod 2) 2 1 = 0`, so the normalized
Bernstein polynomials are not linearly independent.
-/
lemma bernstein_basis_char_sensitivity_counterexample :
    ¬ LinearIndependent (ZMod 2) (bernsteinPoly (ZMod 2) 2) := by
  intro h_li
  have h_zero : bernsteinPoly (ZMod 2) 2 1 = 0 := by
    unfold bernsteinPoly
    have h_choose : (Nat.choose 2 ((1 : Fin 3) : ℕ) : ZMod 2) = 0 := by decide
    rw [h_choose, zero_smul]
  exact h_li.ne_zero 1 h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (F : Type*) [Field F] [CharZero F] (m : ℕ) : True := by
  have _ := m
  fail_if_success
    (have _ : ¬ LinearIndependent F (bernsteinPoly F m) := by aesop)
  fail_if_success
    (have _ : ¬ LinearIndependent F (bernsteinPoly F m) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.Checks.bernstein_basis_char_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bernstein_basis_char_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module2.Chapter3.Checks
