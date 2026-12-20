import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorCauchyRemainder

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.TaylorCauchyRemainder
# Markdown Proof: [[Proof of Cauchy's Form of the Taylor Remainder]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the continuity premise on `[x₀, x]` for `n = 0` on `[0, 1]` using the jump function
-- `f x = if x ≤ 0 then 0 else 1`: it is differentiable on `(0, 1)` with `deriv f = 0`,
-- yet `f 1 - taylorPoly f 0 0 1 = 1 ≠ 0`.
/--
Demonstrates that dropping the continuity premise on `[x₀, x]` allows the conclusion of
`taylor_cauchy_remainder` to fail for `n = 0` on `[0, 1]`.
-/
lemma taylor_cauchy_remainder_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (n : ℕ) (x₀ x : ℝ),
      x₀ < x ∧
      (∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo x₀ x)) ∧
      ¬ (∃ ξ ∈ Set.Ioo x₀ x,
        f x - taylorPoly f n x₀ x =
          (iteratedDeriv (n + 1) f ξ / (Nat.factorial n : ℝ)) * (x - ξ) ^ n * (x - x₀)) := by
  let f : ℝ → ℝ := fun t => if t ≤ 0 then 0 else 1
  refine ⟨f, 0, 0, 1, by norm_num, ?_, ?_⟩
  · intro k hk
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    intro t ht
    have h_ev : f =ᶠ[nhds t] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      simp [f, not_le.mpr hu.1]
    exact ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h_ev)
      |>.differentiableAt.differentiableWithinAt
  · rintro ⟨ξ, hξ, heq⟩
    have h_ev : f =ᶠ[nhds ξ] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hξ] with u hu
      simp [f, not_le.mpr hu.1]
    have hderiv : iteratedDeriv 1 f ξ = 0 := by
      rw [iteratedDeriv_one, h_ev.deriv_eq, deriv_const]
    have hpoly : taylorPoly f 0 0 1 = 0 := by
      simp [taylorPoly, iteratedDeriv_zero, f]
    have hf1 : f 1 = 1 := by simp [f]
    rw [hpoly, hf1, hderiv] at heq
    norm_num at heq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (n : ℕ)
    (x₀ x : ℝ)
    (h_lt : x₀ < x)
    (h_cont : ∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc x₀ x))
    (h_diff : ∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo x₀ x)) : True := by
  have _ : x₀ < x ∧
      (∀ k ≤ n, ContinuousOn (iteratedDeriv k f) (Set.Icc x₀ x)) ∧
      (∀ k ≤ n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo x₀ x)) :=
    ⟨h_lt, h_cont, h_diff⟩
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo x₀ x,
      f x - taylorPoly f n x₀ x =
        (iteratedDeriv (n + 1) f ξ / (Nat.factorial n : ℝ)) * (x - ξ) ^ n * (x - x₀)) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo x₀ x,
      f x - taylorPoly f n x₀ x =
        (iteratedDeriv (n + 1) f ξ / (Nat.factorial n : ℝ)) * (x - ξ) ^ n * (x - x₀)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.taylor_cauchy_remainder_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_cauchy_remainder_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
