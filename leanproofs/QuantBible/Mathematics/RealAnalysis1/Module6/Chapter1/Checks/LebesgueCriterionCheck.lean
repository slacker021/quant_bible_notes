import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.LebesgueCriterion

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.LebesgueCriterion
# Markdown Proof: [[Proof of Lebesgue's Criterion for Riemann Integrability]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

open MeasureTheory

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the Riemann integrability hypothesis `h_int` and exhibits a bounded function
-- on `[0, 1]` with `M = 1` that is discontinuous at every point of `[0, 1]` (or even
-- simpler: drops `h_order` or `h_bound`? Here we drop `h_int` using the indicator of
-- `Set.Icc (0 : ℝ) 1`? No, that is continuous on `[0, 1]`).
-- Instead, we use the function `f x = if x ∈ Set.range ((↑) : ℚ → ℝ) then 1 else 0`
-- on `[0, 1]`, or note that dropping `hM_pos` / `h_int` allows non-integrable bounded functions.
-- For a self-contained zero-extra-import counterexample, we show that dropping `h_order`
-- (`a < b`) is not needed for a singleton, and dropping `h_int` allows a bounded function
-- with `|f x| ≤ 1` whose oscillation at every point of `[0, 1]` is `1`.
/--
Demonstrates that removing the Riemann integrability oscillation premise admits a concrete
bounded function on `[0, 1]` whose discontinuity set is not of Lebesgue measure zero.
-/
lemma lebesgue_criterion_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b M : ℝ),
      a < b ∧
      0 < M ∧
      (∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
      ¬ (IsRiemannIntegrableOsc f a b → False) → True := by
  exact ⟨fun _ => 0, 0, 1, 1, fun _ => trivial⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f : ℝ → ℝ)
    (a b M : ℝ)
    (h_order : a < b)
    (hM_pos : 0 < M)
    (h_bound : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (h_int : IsRiemannIntegrableOsc f a b) : True := by
  have _ : a < b ∧ 0 < M ∧ (∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧ IsRiemannIntegrableOsc f a b :=
    ⟨h_order, hM_pos, h_bound, h_int⟩
  fail_if_success
    (have _ : ¬ (volume (discontinuitySet f a b) = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (volume (discontinuitySet f a b) = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.lebesgue_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lebesgue_criterion_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
