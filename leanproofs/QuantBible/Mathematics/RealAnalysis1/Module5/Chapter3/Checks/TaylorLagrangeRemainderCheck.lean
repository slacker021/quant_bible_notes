import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorLagrangeRemainder

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorLagrangeRemainder
# Markdown Proof: [[Proof of Lagrange's Form of the Taylor Remainder]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the continuity premise on `[min x₀ x, max x₀ x]` for `n = 0` on `[0, 1]` using the jump
-- function `f t = if t ≤ 0 then 0 else 1`: it is differentiable on `(0, 1)` with `deriv f = 0`,
-- yet `f 1 - f 0 = 1 ≠ 0`.
/--
Demonstrates that dropping the continuity premise on `[min x₀ x, max x₀ x]` allows the conclusion
of `taylor_lagrange_remainder` to fail for `n = 0` on `[0, 1]`.
-/
lemma taylor_lagrange_remainder_sensitivity_counterexample :
    ∃ (n : ℕ) (f : ℝ → ℝ) (x₀ x : ℝ),
      x₀ ≠ x ∧
      (∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x))) ∧
      ¬ (∃ ξ ∈ Set.Ioo (min x₀ x) (max x₀ x),
        f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / (k.factorial : ℝ) * (x - x₀) ^ k =
          iteratedDeriv (n + 1) f ξ / ((n + 1).factorial : ℝ) * (x - x₀) ^ (n + 1)) := by
  let f : ℝ → ℝ := fun t => if t ≤ 0 then 0 else 1
  refine ⟨0, f, 0, 1, by norm_num, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    intro t ht
    have ht0 : 0 < t := by simpa using ht.1
    have ht1 : t < 1 := by simpa using ht.2
    have h_ev : f =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨ht0, ht1⟩] with u hu
      simp [f, not_le.mpr hu.1]
    exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h_ev)
      |>.differentiableAt.differentiableWithinAt
  · rintro ⟨ξ, hξ, heq⟩
    have hξ0 : 0 < ξ := by simpa using hξ.1
    have hξ1 : ξ < 1 := by simpa using hξ.2
    have h_ev : f =ᶠ[nhds ξ] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hξ0, hξ1⟩] with u hu
      simp [f, not_le.mpr hu.1]
    have hderiv : iteratedDeriv 1 f ξ = 0 := by
      rw [iteratedDeriv_one, h_ev.deriv_eq, deriv_const]
    rw [hderiv] at heq
    simp [f, iteratedDeriv_zero] at heq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (n : ℕ)
    (f : ℝ → ℝ)
    (x₀ x : ℝ)
    (hne : x₀ ≠ x)
    (hf_cont : ∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc (min x₀ x) (max x₀ x)))
    (hf_diff : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x))) :
    True := by
  have _ : x₀ ≠ x ∧
      (∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc (min x₀ x) (max x₀ x))) ∧
      (∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (min x₀ x) (max x₀ x))) :=
    ⟨hne, hf_cont, hf_diff⟩
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo (min x₀ x) (max x₀ x),
      f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / (k.factorial : ℝ) * (x - x₀) ^ k =
        iteratedDeriv (n + 1) f ξ / ((n + 1).factorial : ℝ) * (x - x₀) ^ (n + 1)) := by
      simp)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo (min x₀ x) (max x₀ x),
      f x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k f x₀ / (k.factorial : ℝ) * (x - x₀) ^ k =
        iteratedDeriv (n + 1) f ξ / ((n + 1).factorial : ℝ) * (x - x₀) ^ (n + 1)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.taylor_lagrange_remainder_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_lagrange_remainder_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
