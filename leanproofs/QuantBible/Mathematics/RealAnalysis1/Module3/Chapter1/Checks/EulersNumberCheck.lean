import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.EulersNumber

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.EulersNumber
# Markdown Proof: [[Derivation of Euler's Number e]]
# Purpose: Kernel-checked non-degeneracy witness and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Concrete Value Check for Early Terms

lemma eulerSeq_first_two_values :
    eulerSeq 0 = 2 ∧ eulerSeq 1 = (9 : ℝ) / 4 := by
  constructor <;> simp [eulerSeq] <;> norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test

example : True := by
  fail_if_success (have _ : ¬ (2 < eulersNumber ∧ eulersNumber ≤ 3) := by aesop)
  fail_if_success (have _ : ¬ (2 < eulersNumber ∧ eulersNumber ≤ 3) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.eulerSeq_first_two_values' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eulerSeq_first_two_values

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
