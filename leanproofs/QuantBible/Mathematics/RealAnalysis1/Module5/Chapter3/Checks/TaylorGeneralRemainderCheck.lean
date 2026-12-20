import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorGeneralRemainder

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorGeneralRemainder
# Markdown Proof: [[Proof of Taylor's Formula with General Remainder]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the non-vanishing derivative premise `hφ_ne : ∀ t, deriv φ t ≠ 0`
-- (taking `n = 0`, `f = id`, `φ = fun _ => 0`, `x₀ = 0`, `x = 1`).
-- Then the LHS is `1 - 0 = 1`, while the RHS contains `0 / 0 = 0`, so the identity fails.
/--
Demonstrates that removing the non-vanishing derivative premise `deriv φ t ≠ 0`
allows the conclusion of `taylor_general_remainder` to fail.
-/
lemma taylor_general_remainder_sensitivity_counterexample :
    ∃ (n : ℕ) (f φ : ℝ → ℝ) (x₀ x : ℝ),
      x₀ ≠ x ∧
      (∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc (min x₀ x) (max x₀ x))) ∧
      (∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x))) ∧
      ContinuousOn φ (Set.Icc (min x₀ x) (max x₀ x)) ∧
      DifferentiableOn ℝ φ (Set.Ioo (min x₀ x) (max x₀ x)) ∧
      ¬ (∃ ξ ∈ Set.Ioo (min x₀ x) (max x₀ x),
        f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / (k.factorial : ℝ) * (x - x₀) ^ k =
          (1 / (n.factorial : ℝ)) * ((φ x - φ x₀) / deriv φ ξ) *
            iteratedDeriv (n + 1) f ξ * (x - ξ) ^ n) := by
  refine ⟨0, id, fun _ => 0, 0, 1, by norm_num, ?_, ?_,
    continuousOn_const, differentiableOn_const 0, ?_⟩
  · intro k hk
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    simpa [iteratedDeriv_zero] using continuous_id.continuousOn
  · intro k hk
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    simpa [iteratedDeriv_zero] using differentiable_id.differentiableOn
  · rintro ⟨ξ, _, hξ⟩
    simp [iteratedDeriv_zero] at hξ

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (n : ℕ)
    (f φ : ℝ → ℝ)
    (x₀ x : ℝ)
    (hne : x₀ ≠ x)
    (hf_cont : ∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc (min x₀ x) (max x₀ x)))
    (hf_diff : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x)))
    (hφ_cont : ContinuousOn φ (Set.Icc (min x₀ x) (max x₀ x)))
    (hφ_diff : DifferentiableOn ℝ φ (Set.Ioo (min x₀ x) (max x₀ x)))
    (hφ_ne : ∀ t ∈ Set.Ioo (min x₀ x) (max x₀ x), deriv φ t ≠ 0) : True := by
  have _ : x₀ ≠ x ∧
      (∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc (min x₀ x) (max x₀ x))) ∧
      (∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x))) ∧
      ContinuousOn φ (Set.Icc (min x₀ x) (max x₀ x)) ∧
      DifferentiableOn ℝ φ (Set.Ioo (min x₀ x) (max x₀ x)) ∧
      (∀ t ∈ Set.Ioo (min x₀ x) (max x₀ x), deriv φ t ≠ 0) :=
    ⟨hne, hf_cont, hf_diff, hφ_cont, hφ_diff, hφ_ne⟩
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo (min x₀ x) (max x₀ x),
      f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / (k.factorial : ℝ) * (x - x₀) ^ k =
        (1 / (n.factorial : ℝ)) * ((φ x - φ x₀) / deriv φ ξ) *
          iteratedDeriv (n + 1) f ξ * (x - ξ) ^ n) := by simp)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo (min x₀ x) (max x₀ x),
      f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / (k.factorial : ℝ) * (x - x₀) ^ k =
        (1 / (n.factorial : ℝ)) * ((φ x - φ x₀) / deriv φ ξ) *
          iteratedDeriv (n + 1) f ξ * (x - ξ) ^ n) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.taylor_general_remainder_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_general_remainder_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
