import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.SumOfAlgebraicMultiplicities

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.SumOfAlgebraicMultiplicities
# Markdown Proof: [[Proof of Sum of Algebraic Multiplicities Equals Ambient Dimension]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the hypothesis that `s` contains every eigenvalue of `T`
allows a finite subset `s` for which the sum of algebraic multiplicities is strictly
less than `finrank ℂ V`.
-/
lemma sum_of_algebraic_multiplicities_sensitivity_counterexample :
    ∃ (T : Module.End ℂ (Fin 1 → ℂ)) (s : Finset ℂ),
      (∀ μ ∈ s, T.HasEigenvalue μ) ∧
      ∑ μ ∈ s, Module.finrank ℂ (T.maxGenEigenspace μ) ≠ Module.finrank ℂ (Fin 1 → ℂ) := by
  refine ⟨LinearMap.id, ∅, ?_, ?_⟩
  · intro μ hμ
    simp at hμ
  · simp

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V)
    (s : Finset ℂ)
    (h_eigs : ∀ μ : ℂ, μ ∈ s ↔ T.HasEigenvalue μ) : True := by
  let _ := T
  let _ := s
  have _ := h_eigs
  fail_if_success
    (have _ : ¬ (∑ μ ∈ s, Module.finrank ℂ (T.maxGenEigenspace μ) = Module.finrank ℂ V) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∑ μ ∈ s, Module.finrank ℂ (T.maxGenEigenspace μ) = Module.finrank ℂ V) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks.sum_of_algebraic_multiplicities_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_of_algebraic_multiplicities_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks
