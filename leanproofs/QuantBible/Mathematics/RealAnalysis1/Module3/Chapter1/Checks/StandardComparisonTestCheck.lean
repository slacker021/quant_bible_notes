import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.StandardComparisonTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Audit & Sensitivity Checks for `StandardComparisonTest`
- Counterexample showing non-negativity of `a_n` is necessary for the divergence part:
  `a n = -1`, `b n = 0` satisfies `a n ≤ b n` for all `n > 0` and `∑ a_n` diverges,
  yet `∑ b_n` converges to `0`.
- `fail_if_success` smoke test confirming `standard_comparison_test_div` cannot be
  applied without non-negativity of `a_n`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/--
Sensitivity counterexample: if `a_n` is allowed to be negative (`a n = -1 ≤ b n = 0`),
then `∑ a_n` diverges while `∑ b_n` converges to `0`.
-/
theorem standard_comparison_test_div_requires_nonneg :
    ∃ (a b : ℕ → ℝ) (N : ℕ),
      (∀ n : ℕ, 0 ≤ b n) ∧
      (∀ n : ℕ, N < n → a n ≤ b n) ∧
      (¬ ∃ S : ℝ, Filter.Tendsto (partialSum a) Filter.atTop (nhds S)) ∧
      (∃ T : ℝ, Filter.Tendsto (partialSum b) Filter.atTop (nhds T)) := by
  let a : ℕ → ℝ := fun _ => -1
  let b : ℕ → ℝ := fun _ => 0
  refine ⟨a, b, 0, ?_, ?_, ?_, ?_⟩
  · intro _; dsimp [b]; linarith
  · intro _ _; dsimp [a, b]; norm_num
  · rintro ⟨S, hS⟩
    have h_eq : ∀ n : ℕ, partialSum a n = -(n : ℝ) := by
      intro n
      simp [partialSum, a]
    have h_ev : ∀ᶠ n in Filter.atTop, dist (partialSum a n) S < 1 :=
      Metric.tendsto_atTop.mp hS 1 (by norm_num) |> fun ⟨M, hM⟩ =>
        Filter.eventually_atTop.mpr ⟨M, hM⟩
    rcases Filter.eventually_atTop.mp h_ev with ⟨M, hM⟩
    let n : ℕ := max M (Nat.ceil (|S| + 2))
    have hn_M : M ≤ n := le_max_left _ _
    have hn_ceil : |S| + 2 ≤ (n : ℝ) := by
      have h1 : Nat.ceil (|S| + 2) ≤ n := le_max_right _ _
      exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have hdist : dist (partialSum a n) S < 1 := hM n hn_M
    rw [Real.dist_eq, h_eq n] at hdist
    have h_abs : |-(n : ℝ) - S| ≥ (n : ℝ) - |S| := by
      have := abs_sub_abs_le_abs_sub (-(n : ℝ)) S
      simp [abs_neg, Nat.abs_cast] at this
      linarith
    linarith
  · refine ⟨0, ?_⟩
    have h_eq : partialSum b = fun _ => 0 := by
      ext n
      simp [partialSum, b]
    rw [h_eq]
    exact tendsto_const_nhds

/-- Smoke test: `standard_comparison_test_div` rejects missing `ha_nonneg`. -/
example (a b : ℕ → ℝ) (N : ℕ)
    (_hb_nonneg : ∀ n : ℕ, 0 ≤ b n)
    (_h_le : ∀ n : ℕ, N < n → a n ≤ b n)
    (_ha_div : ¬ ∃ S : ℝ, Filter.Tendsto (partialSum a) Filter.atTop (nhds S)) :
    True := by
  fail_if_success
    have _ : ¬ ∃ T : ℝ, Filter.Tendsto (partialSum b) Filter.atTop (nhds T) :=
      standard_comparison_test_div a b N (by assumption) _hb_nonneg _h_le _ha_div
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.standard_comparison_test_div_requires_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms standard_comparison_test_div_requires_nonneg

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
