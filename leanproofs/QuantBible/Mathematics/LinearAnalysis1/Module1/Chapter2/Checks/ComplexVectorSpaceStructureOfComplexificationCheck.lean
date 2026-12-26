import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.ComplexVectorSpaceStructureOfComplexification

/-!
# Audit File for: ComplexVectorSpaceStructureOfComplexification
# Markdown Proof: [[Proof of Complex Vector Space Structure of Complexification]]
# Purpose: Kernel-checked hypothesis-sensitivity check and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks

-- Audit 1: Hypothesis-Sensitivity Check
-- Demonstrates that the complexification distinguishes the imaginary unit action
-- from real scalar multiplication: i • (1 + i0) ≠ (1 + i0).
/--
Demonstrates that complex scalar multiplication on `Complexification ℝ` is
genuinely non-trivial and does not collapse to the identity map.
-/
lemma complexification_i_action_nondegenerate :
    (Complex.I : ℂ) • (⟨1, 0⟩ : Complexification ℝ) ≠ ⟨1, 0⟩ := by
  intro h
  have hre : ((Complex.I : ℂ) • (⟨1, 0⟩ : Complexification ℝ)).re = (1 : ℝ) :=
    congrArg Complexification.re h
  simp at hre

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example (V : Type*) [AddCommGroup V] [Module ℝ V] (u₁ u₂ : V) (a : ℝ) : True := by
  have _ := (u₁, u₂, a)
  fail_if_success
    (have _ : realEmbedding (u₁ + u₂) ≠ realEmbedding u₁ + realEmbedding u₂ := by aesop)
  fail_if_success
    (have _ : realEmbedding (a • u₁) ≠ (a : ℂ) • realEmbedding u₁ := by aesop)
  fail_if_success
    (have _ : ¬ Function.Injective (realEmbedding (V := V)) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks.complexification_i_action_nondegenerate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complexification_i_action_nondegenerate

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter2.Checks
