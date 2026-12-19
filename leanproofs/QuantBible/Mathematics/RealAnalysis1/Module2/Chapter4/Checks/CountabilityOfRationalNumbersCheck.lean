-- Targeted import of the primary proof module
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.CountabilityOfRationalNumbers

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.CountabilityOfRationalNumbers
# Markdown Proof: [[Proof of the Countability of the Rational Numbers]]
# Purpose: Hypothesis-sensitivity note and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Both target theorems quantify strictly over canonical types (`ℚ` and `ℝ`) with no
-- custom `Prop` premises. As a structural sensitivity check on the proof's denominator
-- guard (`q ≠ 0`), allowing `q = 0` collapses the fiber map `p ↦ p / q` to a constant
-- junk-value map, breaking injectivity.

/--
Demonstrates that removing the non-zero denominator condition (`q ≠ 0`) breaks the
injectivity of the fraction map `p ↦ (p : ℝ) / (q : ℝ)`.
-/
lemma zero_denominator_breaks_injectivity :
    ∃ q : ℕ, ¬ Function.Injective (fun p : ℤ => (p : ℝ) / (q : ℝ)) := by
  refine ⟨0, ?_⟩
  intro h_inj
  have h_eq : ((0 : ℤ) : ℝ) / ((0 : ℕ) : ℝ) = ((1 : ℤ) : ℝ) / ((0 : ℕ) : ℝ) := by
    simp
  have h_contra : (0 : ℤ) = 1 := h_inj h_eq
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Verifies that standard automated solvers cannot derive the negation of either conclusion.
example : True := by
  fail_if_success
    (have _ : ¬ (Set.range ((↑) : ℚ → ℝ)).Countable := by aesop)
  fail_if_success
    (have _ : ¬ Countable ℚ := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.zero_denominator_breaks_injectivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_denominator_breaks_injectivity

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks
