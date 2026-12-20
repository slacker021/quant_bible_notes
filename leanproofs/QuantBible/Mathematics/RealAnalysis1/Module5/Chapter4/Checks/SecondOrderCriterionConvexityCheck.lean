import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.SecondOrderCriterionConvexity

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.SecondOrderCriterionConvexity
# Markdown Proof: [[Proof of Second-Order Differential Criterion for Convexity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Weakens `0 < f''(x)` to `0 ≤ f''(x)` (showing the converse of Proposition 2 fails):
-- `f(x) = x` on `Set.univ` is twice differentiable with `f''(x) = 0 ≥ 0` everywhere,
-- yet `f` is NOT strictly convex on `Set.univ`.
/--
Demonstrates that weakening strict positivity `0 < deriv (deriv f) x` to non-negativity
`0 ≤ deriv (deriv f) x` admits a twice differentiable function `f(x) = x` on `Set.univ`
that is not strictly convex.
-/
lemma second_order_criterion_sensitivity_counterexample :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      IsOpen s ∧
      Convex ℝ s ∧
      DifferentiableOn ℝ f s ∧
      DifferentiableOn ℝ (deriv f) s ∧
      (∀ x ∈ s, 0 ≤ deriv (deriv f) x) ∧
      ¬ StrictConvexOn ℝ s f := by
  refine ⟨Set.univ, id, isOpen_univ, convex_univ, differentiable_id.differentiableOn, ?_, ?_, ?_⟩
  · have h : deriv (id : ℝ → ℝ) = fun _ => 1 := by ext x; simp
    rw [h]
    exact (differentiable_const (1 : ℝ)).differentiableOn
  · intro x _
    have h : deriv (id : ℝ → ℝ) = fun _ => 1 := by ext y; simp
    rw [h, deriv_const]
  · intro hsc
    have h := hsc.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (by norm_num)
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      (by norm_num : (1 : ℝ) / 2 + (1 : ℝ) / 2 = 1)
    norm_num at h

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hf' : DifferentiableOn ℝ (deriv f) s)
    (hderiv2 : ∀ x ∈ s, 0 < deriv (deriv f) x) : True := by
  have _ : IsOpen s ∧ Convex ℝ s ∧ DifferentiableOn ℝ f s ∧
      DifferentiableOn ℝ (deriv f) s ∧ (∀ x ∈ s, 0 < deriv (deriv f) x) :=
    ⟨hs_open, hs_conv, hf, hf', hderiv2⟩
  fail_if_success
    (have _ : ¬ StrictConvexOn ℝ s f := by aesop)
  fail_if_success
    (have _ : ¬ StrictConvexOn ℝ s f := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.second_order_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_order_criterion_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
