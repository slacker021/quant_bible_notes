import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.AbsoluteConvergence

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.AbsoluteConvergence
# Markdown Proof: [[Proof that Absolute Convergence Implies Convergence for Improper Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter MeasureTheory Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the absolute convergence premise `h_abs_conv` and exhibits a constant
-- function that is interval integrable on every `[0, B]` yet fails to converge.
/--
Demonstrates that removing the absolute convergence premise admits a locally
integrable function on `[0, ∞)` whose improper integral fails to converge to any
finite real number.
-/
lemma absolute_convergence_sensitivity_counterexample :
    ∃ (a : ℝ) (f : ℝ → ℝ),
      (∀ B ≥ a, IntervalIntegrable f volume a B) ∧
      ¬ (∃ L : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 L)) := by
  refine ⟨0, fun _ => (1 : ℝ), ?_, ?_⟩
  · intro B _
    exact intervalIntegrable_const
  · rintro ⟨L, hL⟩
    have h_eq : (fun B : ℝ => ∫ _x in (0 : ℝ)..B, (1 : ℝ)) = fun B : ℝ => B := by
      ext B
      simp
    rw [h_eq] at hL
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_id L hL

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (a : ℝ)
    (f : ℝ → ℝ)
    (L_abs : ℝ)
    (h_int_f : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (h_abs_conv : Tendsto (fun B => ∫ x in a..B, |f x|) atTop (𝓝 L_abs)) : True := by
  have _ := And.intro h_int_f h_abs_conv
  fail_if_success
    (have _ : ¬ (∃ L : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 L) ∧ |L| ≤ L_abs) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∃ L : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 L) ∧ |L| ≤ L_abs) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.absolute_convergence_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absolute_convergence_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
