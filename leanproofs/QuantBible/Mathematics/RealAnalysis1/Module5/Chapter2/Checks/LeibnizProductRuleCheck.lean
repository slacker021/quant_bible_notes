import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.LeibnizProductRule

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.LeibnizProductRule
# Markdown Proof: [[Proof of The Leibniz Product Rule]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the differentiability premise `hf` on `f` and exhibits a step function `f`
-- multiplied by the constant function `g = 1`, which fails to be differentiable at `0`.
/--
Demonstrates that removing the differentiability premise on `f` admits a concrete
pair `(f, g)` on `Set.univ` with `0` as an accumulation point and `g` differentiable,
whose product `f * g` fails to have derivative
`derivWithin f E x₀ * g x₀ + f x₀ * derivWithin g E x₀` at `0`.
-/
lemma leibniz_product_rule_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f g : ℝ → ℝ) (x₀ : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      DifferentiableWithinAt ℝ g E x₀ ∧
      ¬ HasDerivWithinAt
          (fun x => f x * g x)
          (derivWithin f E x₀ * g x₀ + f x₀ * derivWithin g E x₀)
          E x₀ := by
  let f : ℝ → ℝ := fun x => if x < 0 then 0 else 1
  let g : ℝ → ℝ := fun _ => 1
  refine ⟨Set.univ, f, g, 0, Set.mem_univ 0, ?_, ?_, ?_⟩
  · rw [accPt_iff_frequently, frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, hball ?_, ne_of_gt (half_pos hε), Set.mem_univ _⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  · exact differentiableWithinAt_const 1
  · intro h_deriv
    have h_cont : ContinuousWithinAt (fun x => f x * g x) Set.univ 0 :=
      h_deriv.continuousWithinAt
    rw [continuousWithinAt_univ, Metric.continuousAt_iff] at h_cont
    obtain ⟨δ, hδ, h_close⟩ := h_cont (1 / 2) (by norm_num)
    have h_neg_dist : dist (-(δ / 2)) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (half_pos hδ)]
      linarith
    have h_val : dist (f (-(δ / 2)) * g (-(δ / 2))) (f 0 * g 0) < 1 / 2 := h_close h_neg_dist
    have hf_neg : f (-(δ / 2)) = 0 := by
      dsimp only [f]
      exact ite_eq_left (by linarith)
    have hf_zero : f 0 = 1 := by
      dsimp only [f]
      exact ite_eq_right (by linarith)
    dsimp only [g] at h_val
    rw [hf_neg, hf_zero, Real.dist_eq] at h_val
    norm_num at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f g : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (hf : DifferentiableWithinAt ℝ f E x₀)
    (hg : DifferentiableWithinAt ℝ g E x₀) : True := by
  have _ : x₀ ∈ E ∧ AccPt x₀ (𝓟 E) ∧ DifferentiableWithinAt ℝ f E x₀ ∧
      DifferentiableWithinAt ℝ g E x₀ :=
    ⟨h_mem, h_acc, hf, hg⟩
  fail_if_success
    (have _ :
        ¬ HasDerivWithinAt
            (fun x => f x * g x)
            (derivWithin f E x₀ * g x₀ + f x₀ * derivWithin g E x₀)
            E x₀ := by aesop)
  fail_if_success
    (have _ :
        ¬ HasDerivWithinAt
            (fun x => f x * g x)
            (derivWithin f E x₀ * g x₀ + f x₀ * derivWithin g E x₀)
            E x₀ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.leibniz_product_rule_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leibniz_product_rule_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
