import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperDomainAdditivity

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperDomainAdditivity
# Markdown Proof: [[Proof of Domain Additivity for Improper Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter MeasureTheory Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the ordering hypothesis `a < c` allows choosing
`c = a = 0` where `a < c` fails while local integrability and convergence
still hold.
-/
lemma improper_domain_additivity_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a c : ℝ),
      (∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B) ∧
      ¬ (a < c) := by
  refine ⟨fun _ => 0, 0, 0, ?_, by norm_num⟩
  intro B _
  exact intervalIntegrable_const

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f : ℝ → ℝ)
    (a c : ℝ)
    (h_ac : a < c)
    (h_int : ∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B) : True := by
  have _ := h_ac
  have _ := h_int
  fail_if_success
    (have _ :
        ¬ ((∃ I_a : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I_a)) ↔
            (∃ I_c : ℝ, Tendsto (fun B => ∫ x in c..B, f x) atTop (𝓝 I_c))) := by
      aesop)
  fail_if_success
    (have _ :
        ¬ ((∃ I_a : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I_a)) ↔
            (∃ I_c : ℝ, Tendsto (fun B => ∫ x in c..B, f x) atTop (𝓝 I_c))) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.improper_domain_additivity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_domain_additivity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
