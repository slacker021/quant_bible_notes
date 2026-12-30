import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.AbelsTest

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.AbelsTest
# Markdown Proof: [[Proof of Abel's Test for Improper Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter Topology MeasureTheory intervalIntegral

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the uniform boundedness premise `h_g_bound` and exhibits a concrete
-- model satisfying the remaining hypotheses for which `h_g_bound` fails.
/--
Demonstrates that removing the uniform boundedness requirement admits the
unbounded monotonic continuously differentiable function `g(x) = x` on `[0, ∞)`,
which fails every uniform bound `|g(x)| ≤ K`.
-/
lemma abels_test_sensitivity_counterexample :
    ∃ (f g g' : ℝ → ℝ) (a I : ℝ),
      (∀ B ≥ a, IntervalIntegrable f volume a B) ∧
      (∀ B ≥ a, ∀ x ∈ Set.Icc a B, HasDerivAt g (g' x) x) ∧
      (∀ B ≥ a, ContinuousOn g' (Set.Icc a B)) ∧
      Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I) ∧
      (MonotoneOn g (Set.Ici a) ∨ AntitoneOn g (Set.Ici a)) ∧
      ¬ (∃ K > 0, ∀ x ≥ a, |g x| ≤ K) := by
  refine ⟨fun _ => 0, fun x => x, fun _ => 1, 0, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B _
    exact intervalIntegrable_const
  · intro B _ x _
    exact hasDerivAt_id x
  · intro B _
    exact continuousOn_const
  · simp
  · left
    intro x _ y _ hxy
    exact hxy
  · rintro ⟨K, hK_pos, h_bound⟩
    have h1 := h_bound (K + 1) (by linarith)
    rw [abs_of_pos (by linarith)] at h1
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f g g' : ℝ → ℝ)
    (a I K : ℝ)
    (h_K_pos : 0 < K)
    (h_f_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (h_g_deriv : ∀ B ≥ a, ∀ x ∈ Set.Icc a B, HasDerivAt g (g' x) x)
    (h_g'_cont : ∀ B ≥ a, ContinuousOn g' (Set.Icc a B))
    (h_f_conv : Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I))
    (h_g_mono : MonotoneOn g (Set.Ici a) ∨ AntitoneOn g (Set.Ici a))
    (h_g_bound : ∀ x ≥ a, |g x| ≤ K) : True := by
  have _ := And.intro h_K_pos (And.intro h_f_int (And.intro h_g_deriv
    (And.intro h_g'_cont (And.intro h_f_conv (And.intro h_g_mono h_g_bound)))))
  fail_if_success
    (have _ : ¬ (∃ I_fg : ℝ, Tendsto (fun B => ∫ x in a..B, f x * g x) atTop (𝓝 I_fg)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ I_fg : ℝ, Tendsto (fun B => ∫ x in a..B, f x * g x) atTop (𝓝 I_fg)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.abels_test_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abels_test_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
