import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.CauchyMaclaurinIntegralTest

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Hypothesis-Sensitivity Counterexample and Smoke Test
# Companion Proof: `QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4`
  (`CauchyMaclaurinIntegralTest`)
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter Topology

/--
Demonstrates sensitivity to the monotonicity premise in `cauchy_maclaurin_integral_test`:
the constant function `f(x) = 1` is continuous, non-increasing, and non-negative, while
its series diverges.
-/
lemma constant_one_not_summable :
    ∃ f : ℝ → ℝ,
      ContinuousOn f (Set.Ici 1) ∧
      AntitoneOn f (Set.Ici 1) ∧
      (∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ f x) ∧
      ¬ Summable (fun n : ℕ => f (n + 1)) := by
  refine ⟨fun _ => 1, continuousOn_const, fun _ _ _ _ _ => le_rfl,
    fun _ _ => zero_le_one, ?_⟩
  intro h
  have h0 := h.tendsto_atTop_zero
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have := tendsto_nhds_unique h0 h1
  norm_num at this

/--
Smoke test verifying that automated solvers cannot derive a contradiction from the
hypotheses of `cauchy_maclaurin_integral_test`.
-/
example
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f (Set.Ici 1))
    (h_anti : AntitoneOn f (Set.Ici 1))
    (h_nonneg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ f x) :
    Summable (fun n : ℕ => f (n + 1)) ↔
      ∃ I : ℝ, Tendsto (fun B : ℝ => ∫ x in (1 : ℝ)..B, f x) atTop (𝓝 I) := by
  fail_if_success linarith
  exact cauchy_maclaurin_integral_test f h_cont h_anti h_nonneg

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.constant_one_not_summable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms constant_one_not_summable

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
