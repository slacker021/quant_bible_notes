import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.MonotonicityCriterion

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.MonotonicityCriterion
# Markdown Proof: [[Proof of the Monotonicity Criterion for Non-Negative Improper Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter MeasureTheory Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the non-negativity hypothesis admits the constant function `f(x) = -1`
on `[0, ∞)`, which is interval integrable on every compact subinterval `[0, B]` yet whose
accumulation function `F(B) = -B` is not monotonically non-decreasing on `[0, ∞)`.
-/
lemma monotonicity_criterion_nonneg_improper_integral_sensitivity_counterexample :
    ∃ (a : ℝ) (f : ℝ → ℝ),
      (∀ B, a ≤ B → IntervalIntegrable f volume a B) ∧
      ¬ MonotoneOn (fun B => ∫ x in a..B, f x) (Set.Ici a) := by
  refine ⟨0, fun _ => -1, ?_, ?_⟩
  · intro B _
    exact intervalIntegrable_const
  · intro h_mono
    have h_le : (∫ x in (0 : ℝ)..0, (-1 : ℝ)) ≤ (∫ x in (0 : ℝ)..1, (-1 : ℝ)) :=
      h_mono (Set.mem_Ici.mpr le_rfl) (by norm_num) (by norm_num)
    simp at h_le
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (a : ℝ)
    (f : ℝ → ℝ)
    (h_nonneg : ∀ x, a ≤ x → 0 ≤ f x)
    (h_int : ∀ B, a ≤ B → IntervalIntegrable f volume a B) : True := by
  have _ := And.intro h_nonneg h_int
  fail_if_success
    (have _ : ¬ MonotoneOn (fun B => ∫ x in a..B, f x) (Set.Ici a) := by aesop)
  fail_if_success
    (have _ : ¬ MonotoneOn (fun B => ∫ x in a..B, f x) (Set.Ici a) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.monotonicity_criterion_nonneg_improper_integral_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_criterion_nonneg_improper_integral_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
