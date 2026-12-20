import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.DifferentiabilityImpliesContinuity

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.DifferentiabilityImpliesContinuity
# Markdown Proof: [[Proof that Differentiability Implies Continuity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the differentiability premise `h_diff` and exhibits a concrete step function
-- on `Set.univ` that is discontinuous at `0`.
/--
Demonstrates that removing the differentiability premise admits a concrete function
on `Set.univ` with `0` as an accumulation point that fails to be continuous at `0`.
-/
lemma differentiability_implies_continuity_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      ¬ ContinuousWithinAt f E x₀ := by
  let f : ℝ → ℝ := fun x => if x < 0 then 0 else 1
  refine ⟨Set.univ, f, 0, Set.mem_univ 0, ?_, ?_⟩
  · rw [accPt_iff_frequently, frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, hball ?_, ne_of_gt (half_pos hε), Set.mem_univ _⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  · intro h_cont
    rw [continuousWithinAt_univ, Metric.continuousAt_iff] at h_cont
    obtain ⟨δ, hδ, h_close⟩ := h_cont (1 / 2) (by norm_num)
    have h_neg_dist : dist (-(δ / 2)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have h_val : dist (f (-(δ / 2))) (f 0) < 1 / 2 := h_close h_neg_dist
    have hf_neg : f (-(δ / 2)) = 0 := by
      dsimp only [f]
      exact ite_eq_left (by linarith)
    have hf_zero : f 0 = 1 := by
      dsimp only [f]
      exact ite_eq_right (by linarith)
    rw [hf_neg, hf_zero, Real.dist_eq] at h_val
    norm_num at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (h_diff : DifferentiableWithinAt ℝ f E x₀) : True := by
  have _ : x₀ ∈ E ∧ AccPt x₀ (𝓟 E) ∧ DifferentiableWithinAt ℝ f E x₀ :=
    ⟨h_mem, h_acc, h_diff⟩
  fail_if_success
    (have _ : ¬ ContinuousWithinAt f E x₀ := by aesop)
  fail_if_success
    (have _ : ¬ ContinuousWithinAt f E x₀ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.differentiability_implies_continuity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiability_implies_continuity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks
