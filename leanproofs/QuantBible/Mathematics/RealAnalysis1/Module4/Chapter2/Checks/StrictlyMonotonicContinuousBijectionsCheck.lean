import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.StrictlyMonotonicContinuousBijections
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.StrictlyMonotonicContinuousBijections
# Markdown Proof: [[Proof of Strictly Monotonic Continuous Bijections]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `StrictMonoOn f I ∨ StrictAntiOn f I` and exhibits the piecewise function
-- `f(x) = x` for `x < 1` and `f(x) = x - 1` for `x ≥ 1` on `[0, 2]`, whose image is `[0, 1]`
-- (order-connected) yet `f` is discontinuous at `x = 1`.
/--
Demonstrates that removing the strict monotonicity premise allows a discontinuous function on an
interval to have an order-connected image.
-/
lemma strictly_monotonic_continuous_bijections_sensitivity_counterexample :
    ∃ (I : Set ℝ) (f : ℝ → ℝ),
      Set.OrdConnected I ∧
      ¬ (StrictMonoOn f I ∨ StrictAntiOn f I) ∧
      Set.OrdConnected (f '' I) ∧
      ¬ ContinuousOn f I := by
  classical
  let I : Set ℝ := Set.Icc 0 2
  let f : ℝ → ℝ := fun x => if x < 1 then x else x - 1
  have h_image : f '' I = Set.Icc 0 1 := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      dsimp only [f]
      split_ifs with hlt
      · exact ⟨hx.1, hlt.le⟩
      · exact ⟨by linarith, by linarith [hx.2]⟩
    · intro hy
      refine ⟨y + 1, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      dsimp only [f]
      have h_not_lt : ¬ (y + 1 < 1) := by linarith [hy.1]
      rw [ite_eq_right h_not_lt]
      ring
  have h_not_mono : ¬ (StrictMonoOn f I ∨ StrictAntiOn f I) := by
    rintro (h_inc | h_dec)
    · have h01 : f 0 < f 1 :=
        h_inc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      dsimp only [f] at h01
      norm_num at h01
    · have h0h : f (1 / 2) < f 0 :=
        h_dec ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
      dsimp only [f] at h0h
      norm_num at h0h
  have h_not_cont : ¬ ContinuousOn f I := by
    intro h_cont
    have h_at : ContinuousWithinAt f I 1 := h_cont 1 ⟨by norm_num, by norm_num⟩
    rw [Metric.continuousWithinAt_iff] at h_at
    obtain ⟨δ, hδ, h_ball⟩ := h_at (1 / 2) (by norm_num)
    let x : ℝ := max (1 / 2) (1 - δ / 2)
    have hx_mem : x ∈ I := by
      refine ⟨?_, ?_⟩
      · exact le_trans (by norm_num) (le_max_left _ _)
      · exact max_le (by norm_num) (by linarith)
    have hx_lt_one : x < 1 := max_lt (by norm_num) (by linarith)
    have hdist : dist x 1 < δ := by
      rw [Real.dist_eq, abs_lt]
      have h_ge : 1 - δ / 2 ≤ x := le_max_right _ _
      exact ⟨by linarith, by linarith⟩
    have hfdist : dist (f x) (f 1) < 1 / 2 := h_ball hx_mem hdist
    have hfx : f x = x := ite_eq_left hx_lt_one
    have hf1 : f 1 = 0 := by dsimp only [f]; norm_num
    rw [hfx, hf1, Real.dist_eq, abs_lt] at hfdist
    have hx_ge_half : (1 / 2 : ℝ) ≤ x := le_max_left _ _
    linarith
  refine ⟨I, f, Set.ordConnected_Icc, h_not_mono, ?_, h_not_cont⟩
  rw [h_image]
  exact Set.ordConnected_Icc

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (I : Set ℝ)
    (h_interval : Set.OrdConnected I)
    (f : ℝ → ℝ)
    (h_mono : StrictMonoOn f I ∨ StrictAntiOn f I) : True := by
  have _ := And.intro h_interval h_mono
  fail_if_success
    (have _ : ¬ (ContinuousOn f I ↔ Set.OrdConnected (f '' I)) := by aesop)
  fail_if_success
    (have _ : ¬ (ContinuousOn f I ↔ Set.OrdConnected (f '' I)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.strictly_monotonic_continuous_bijections_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strictly_monotonic_continuous_bijections_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
