import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.ElementaryArithmeticPropertiesOfVectorSpaces

/-!
# Audit File: Chapter 2 Elementary Arithmetic Properties of Vector Spaces
# Markdown Proof: [[Proof of Elementary Arithmetic Properties of Vector Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the vanishing scalar-multiple premise `h_av` from
`proposition_5` admits a concrete model over `ℝ` where both the scalar and
the vector are non-zero.
-/
lemma proposition_5_sensitivity_counterexample :
    ∃ (a v : ℝ), ¬ (a = (0 : ℝ) ∨ v = (0 : ℝ)) := by
  refine ⟨1, 1, ?_⟩
  rintro (h | h) <;> exact one_ne_zero h

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (a : F) (v : V) (h_av : a • v = (0 : V)) : True := by
  have _ := h_av
  fail_if_success
    (have _ : ¬ (a = (0 : F) ∨ v = (0 : V)) := by aesop)
  fail_if_success
    (have _ : ¬ (a = (0 : F) ∨ v = (0 : V)) := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks.proposition_5_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_5_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks
