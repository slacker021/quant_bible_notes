import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.ChainRule

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.ChainRule
# Markdown Proof: [[Proof of The Chain Rule]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the differentiability premise `hg` on `g` at `f x₀` and exhibits
-- `f = id` composed with a step function `g`, which fails to be differentiable at `0`.
/--
Demonstrates that removing the differentiability premise on `g` at `f x₀` admits
a concrete pair `(f, g)` on `Set.univ` with `0` as an accumulation point and `f`
differentiable, whose composition `g ∘ f` fails to have derivative
`derivWithin g Y (f x₀) * derivWithin f X x₀` at `0`.
-/
lemma chain_rule_sensitivity_counterexample :
    ∃ (X Y : Set ℝ) (f g : ℝ → ℝ) (x₀ : ℝ),
      Set.MapsTo f X Y ∧
      x₀ ∈ X ∧
      AccPt x₀ (𝓟 X) ∧
      AccPt (f x₀) (𝓟 Y) ∧
      DifferentiableWithinAt ℝ f X x₀ ∧
      ¬ HasDerivWithinAt
          (g ∘ f)
          (derivWithin g Y (f x₀) * derivWithin f X x₀)
          X x₀ := by
  let f : ℝ → ℝ := fun x => x
  let g : ℝ → ℝ := fun y => if y < 0 then 0 else 1
  refine ⟨Set.univ, Set.univ, f, g, 0, Set.mapsTo_univ _ _, Set.mem_univ 0, ?_, ?_, ?_, ?_⟩
  · rw [accPt_iff_frequently, frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, hball ?_, ne_of_gt (half_pos hε), Set.mem_univ _⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  · rw [accPt_iff_frequently, frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, hball ?_, ne_of_gt (half_pos hε), Set.mem_univ _⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  · exact differentiableWithinAt_id
  · intro h_deriv
    have h_cont : ContinuousWithinAt (g ∘ f) Set.univ 0 := h_deriv.continuousWithinAt
    rw [continuousWithinAt_univ, Metric.continuousAt_iff] at h_cont
    obtain ⟨δ, hδ, h_close⟩ := h_cont (1 / 2) (by norm_num)
    have h_neg_dist : dist (-(δ / 2)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have h_val : dist ((g ∘ f) (-(δ / 2))) ((g ∘ f) 0) < 1 / 2 := h_close h_neg_dist
    have hg_neg : (g ∘ f) (-(δ / 2)) = 0 := by
      dsimp only [Function.comp, f, g]
      exact ite_eq_left (by linarith)
    have hg_zero : (g ∘ f) 0 = 1 := by
      dsimp only [Function.comp, f, g]
      exact ite_eq_right (by linarith)
    rw [hg_neg, hg_zero, Real.dist_eq] at h_val
    norm_num at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (X Y : Set ℝ)
    (f g : ℝ → ℝ)
    (x₀ : ℝ)
    (h_maps : Set.MapsTo f X Y)
    (h_mem : x₀ ∈ X)
    (h_acc : AccPt x₀ (𝓟 X))
    (hy_acc : AccPt (f x₀) (𝓟 Y))
    (hf : DifferentiableWithinAt ℝ f X x₀)
    (hg : DifferentiableWithinAt ℝ g Y (f x₀)) : True := by
  have _ : Set.MapsTo f X Y ∧ x₀ ∈ X ∧ AccPt x₀ (𝓟 X) ∧ AccPt (f x₀) (𝓟 Y) ∧
      DifferentiableWithinAt ℝ f X x₀ ∧ DifferentiableWithinAt ℝ g Y (f x₀) :=
    ⟨h_maps, h_mem, h_acc, hy_acc, hf, hg⟩
  fail_if_success
    (have _ :
        ¬ HasDerivWithinAt
            (g ∘ f)
            (derivWithin g Y (f x₀) * derivWithin f X x₀)
            X x₀ := by aesop)
  fail_if_success
    (have _ :
        ¬ HasDerivWithinAt
            (g ∘ f)
            (derivWithin g Y (f x₀) * derivWithin f X x₀)
            X x₀ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.chain_rule_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chain_rule_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
