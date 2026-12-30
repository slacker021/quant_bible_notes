import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ComparisonTests

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ComparisonTests
# Markdown Proof: [[Proof of the Direct and Limit Comparison Tests for Improper Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter Topology MeasureTheory intervalIntegral

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the non-negativity premise `h_nonneg` from `direct_comparison_converges`
-- and exhibits `f(x) = -1`, `g(x) = 0` on `[0, ∞)` where `g` converges to `0`
-- and `f ≤ g`, yet `f` fails to converge to any finite real number.
/--
Demonstrates that removing the non-negativity premise `0 ≤ f(x)` from the
Direct Comparison Test admits a concrete pair `f(x) = -1 ≤ 0 = g(x)` on `[0, ∞)`
such that the improper integral of `g` converges to `0` while the improper
integral of `f` fails to converge.
-/
lemma direct_comparison_sensitivity_counterexample :
    ∃ (a J : ℝ) (f g : ℝ → ℝ),
      (∀ B ≥ a, IntervalIntegrable f volume a B) ∧
      (∀ B ≥ a, IntervalIntegrable g volume a B) ∧
      (∀ x ≥ a, f x ≤ g x) ∧
      Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 J) ∧
      ¬ (∃ I : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I)) := by
  refine ⟨0, 0, fun _ => (-1 : ℝ), fun _ => (0 : ℝ), ?_, ?_, ?_, ?_, ?_⟩
  · intro B _
    exact intervalIntegrable_const
  · intro B _
    exact intervalIntegrable_const
  · intro _ _
    norm_num
  · simp
  · rintro ⟨I, hI⟩
    have h_eq : (fun B : ℝ => ∫ _ in (0 : ℝ)..B, (-1 : ℝ)) = fun B : ℝ => -B := by
      ext B
      simp
    rw [h_eq] at hI
    have h_neg : Tendsto (fun B : ℝ => -B) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_id
    exact not_tendsto_nhds_of_tendsto_atBot h_neg I hI

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (a J : ℝ)
    (f g : ℝ → ℝ)
    (hf_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (hg_int : ∀ B ≥ a, IntervalIntegrable g volume a B)
    (h_nonneg : ∀ x ≥ a, 0 ≤ f x)
    (h_le : ∀ x ≥ a, f x ≤ g x)
    (hg_conv : Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 J)) : True := by
  have _ := hf_int
  have _ := hg_int
  have _ := h_nonneg
  have _ := h_le
  have _ := hg_conv
  fail_if_success
    (have _ : ¬ (∃ I : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I) ∧ I ≤ J) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ I : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I) ∧ I ≤ J) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.direct_comparison_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_comparison_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
