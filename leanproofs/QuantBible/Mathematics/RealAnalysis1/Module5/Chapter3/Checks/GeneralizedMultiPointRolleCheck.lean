import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.GeneralizedMultiPointRolle

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.GeneralizedMultiPointRolle
# Markdown Proof: [[Proof of the Generalized Multi-Point Rolle Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the vanishing premise `h_zero : ∀ i, f (x i) = 0` using `f = id` on `[0, 1]` with `n = 1`.
-- Then `iteratedDeriv 1 id ξ = 1 ≠ 0` for every `ξ ∈ (0, 1)`.
/--
Demonstrates that removing the vanishing premise `h_zero : ∀ i, f (x i) = 0` allows the
conclusion of `generalized_multi_point_rolle` to fail on `[0, 1]` for `f = id` and `n = 1`.
-/
lemma generalized_multi_point_rolle_sensitivity_counterexample :
    ∃ (a b : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) (f : ℝ → ℝ),
      1 ≤ n ∧
      StrictMono x ∧
      (∀ i : Fin (n + 1), x i ∈ Set.Icc a b) ∧
      (∀ k : ℕ, k ≤ n - 1 → ContinuousOn (iteratedDeriv k f) (Set.Icc a b)) ∧
      (∀ k : ℕ, k ≤ n - 1 → DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b)) ∧
      ¬ ∃ ξ ∈ Set.Ioo (x 0) (x ⟨n, Nat.lt_succ_self n⟩), iteratedDeriv n f ξ = 0 := by
  refine ⟨0, 1, 1, ![0, 1], id, le_refl 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> norm_num
  · intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [iteratedDeriv_zero]
    exact continuous_id.continuousOn
  · intro k hk
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    rw [iteratedDeriv_zero]
    exact differentiable_id.differentiableOn
  · rintro ⟨ξ, _, hξ⟩
    rw [iteratedDeriv_one, deriv_id] at hξ
    norm_num at hξ

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (a b : ℝ)
    (n : ℕ)
    (hn : 1 ≤ n)
    (x : Fin (n + 1) → ℝ)
    (f : ℝ → ℝ)
    (hx_mono : StrictMono x)
    (hx_mem : ∀ i : Fin (n + 1), x i ∈ Set.Icc a b)
    (h_cont : ∀ k : ℕ, k ≤ n - 1 → ContinuousOn (iteratedDeriv k f) (Set.Icc a b))
    (h_diff : ∀ k : ℕ, k ≤ n - 1 → DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b))
    (h_zero : ∀ i : Fin (n + 1), f (x i) = 0) : True := by
  have _ : 1 ≤ n ∧ StrictMono x ∧
      (∀ i : Fin (n + 1), x i ∈ Set.Icc a b) ∧
      (∀ k : ℕ, k ≤ n - 1 → ContinuousOn (iteratedDeriv k f) (Set.Icc a b)) ∧
      (∀ k : ℕ, k ≤ n - 1 → DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo a b)) ∧
      (∀ i : Fin (n + 1), f (x i) = 0) :=
    ⟨hn, hx_mono, hx_mem, h_cont, h_diff, h_zero⟩
  fail_if_success
    (have _ : ¬ ∃ ξ ∈ Set.Ioo (x 0) (x ⟨n, Nat.lt_succ_self n⟩), iteratedDeriv n f ξ = 0 := by
      aesop)
  fail_if_success
    (have _ : ¬ ∃ ξ ∈ Set.Ioo (x 0) (x ⟨n, Nat.lt_succ_self n⟩), iteratedDeriv n f ξ = 0 := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.generalized_multi_point_rolle_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_multi_point_rolle_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
