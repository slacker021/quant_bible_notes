import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ImageOfIntervalContinuous
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ImageOfIntervalContinuous
# Markdown Proof: [[Proof of the Image of an Interval under Continuous Mappings]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `ContinuousOn f I` and exhibits the step function
-- `f(x) = 0` for `x ≤ 1` and `f(x) = 2` for `x > 1` on `[0, 2]`.
/--
Demonstrates that removing the continuity premise allows a function on an interval to map it
to a set that is not order-connected (not an interval).
-/
lemma image_of_interval_continuous_sensitivity_counterexample :
    ∃ (I : Set ℝ) (f : ℝ → ℝ),
      Set.OrdConnected I ∧
      ¬ ContinuousOn f I ∧
      ¬ Set.OrdConnected (f '' I) := by
  classical
  let I : Set ℝ := Set.Icc 0 2
  let f : ℝ → ℝ := fun x => if x ≤ 1 then 0 else 2
  have h_not_ord : ¬ Set.OrdConnected (f '' I) := by
    intro h_ord
    have h0 : (0 : ℝ) ∈ f '' I := ⟨0, ⟨by norm_num, by norm_num⟩, by norm_num [f]⟩
    have h2 : (2 : ℝ) ∈ f '' I := ⟨2, ⟨by norm_num, by norm_num⟩, by norm_num [f]⟩
    have h1 : (1 : ℝ) ∈ f '' I := h_ord.out h0 h2 ⟨by norm_num, by norm_num⟩
    obtain ⟨c, _, hfc⟩ := h1
    dsimp only [f] at hfc
    split_ifs at hfc <;> norm_num at hfc
  refine ⟨I, f, Set.ordConnected_Icc, ?_, h_not_ord⟩
  intro h_cont
  exact h_not_ord (image_of_interval_continuous I Set.ordConnected_Icc f h_cont)

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (I : Set ℝ)
    (h_interval : Set.OrdConnected I)
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f I) : True := by
  have _ := And.intro h_interval h_cont
  fail_if_success
    (have _ : ¬ Set.OrdConnected (f '' I) := by aesop)
  fail_if_success
    (have _ : ¬ Set.OrdConnected (f '' I) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.image_of_interval_continuous_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms image_of_interval_continuous_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
