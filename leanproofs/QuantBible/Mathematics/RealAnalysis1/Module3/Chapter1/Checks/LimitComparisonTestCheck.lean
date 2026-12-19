import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.LimitComparisonTest
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Audit & Sensitivity Checks for `LimitComparisonTest`
- Counterexample showing `0 < c` is necessary:
  `x n = 1 / (n + 1)^2` and `y n = 1 / (n + 1)` satisfy `0 ≤ x n`, `0 < y n`,
  `x n / y n → 0`, and `∑ x_n` converges while `∑ y_n` diverges.
- `fail_if_success` smoke test confirming `limit_comparison_test` cannot be
  applied without `hc_pos`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/--
Sensitivity counterexample: when `c = 0`, `x n = 1 / (n + 1)^2` and `y n = 1 / (n + 1)`
satisfy `x n / y n → 0`, `∑ x_n` converges, and `∑ y_n` diverges.
-/
theorem limit_comparison_test_requires_pos_limit :
    ∃ (x y : ℕ → ℝ),
      (∀ n : ℕ, 0 ≤ x n) ∧
      (∀ n : ℕ, 0 < y n) ∧
      Filter.Tendsto (fun n => x n / y n) Filter.atTop (nhds 0) ∧
      (∃ X : ℝ, Filter.Tendsto (partialSum x) Filter.atTop (nhds X)) ∧
      (¬ ∃ Y : ℝ, Filter.Tendsto (partialSum y) Filter.atTop (nhds Y)) := by
  let x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) ^ 2
  let y : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hx_nonneg : ∀ n : ℕ, 0 ≤ x n := fun n => by dsimp [x]; positivity
  have hy_pos : ∀ n : ℕ, 0 < y n := fun n => by dsimp [y]; positivity
  refine ⟨x, y, hx_nonneg, hy_pos, ?_, ?_, ?_⟩
  · have h_eq : (fun n => x n / y n) = fun n : ℕ => 1 / ((n : ℝ) + 1) := by
      ext n
      dsimp [x, y]
      have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [h_eq]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [non_negative_series_convergence x hx_nonneg]
    refine ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h_bound : ∀ m : ℕ, 1 ≤ m → partialSum x m ≤ 2 - 1 / (m : ℝ) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases h_eq : m = 0
        · subst h_eq
          simp [partialSum, x]
          norm_num
        · have hm1 : 1 ≤ m := by omega
          have h_ih := ih hm1
          unfold partialSum at h_ih ⊢
          rw [Finset.sum_range_succ]
          dsimp [x]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
          have h_step : 1 / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
            have h_rhs : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) =
                1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
              field_simp; ring
            rw [h_rhs]
            apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
            nlinarith
          push_cast
          linarith
    by_cases hn : n = 0
    · subst hn; simp [partialSum]
    · have h_pos : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
      linarith [h_bound n (by omega)]
  · rintro ⟨Y, hY⟩
    have h_sum : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1)) := by
      have h_has : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1)) Y :=
        (hasSum_iff_tendsto_nat_of_nonneg (fun n => le_of_lt (hy_pos n)) Y).mpr hY
      exact h_has.summable
    have h_not : ¬ Summable (fun n : ℕ => 1 / (n : ℝ)) := Real.not_summable_one_div_natCast
    apply h_not
    have h_shift : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) := by
      convert h_sum using 1; ext n; push_cast; rfl
    exact (summable_nat_add_iff 1).mp h_shift

/-- Smoke test: `limit_comparison_test` rejects missing `hc_pos`. -/
example (x y : ℕ → ℝ) (c : ℝ)
    (_hx_nonneg : ∀ n : ℕ, 0 ≤ x n)
    (_hy_pos : ∀ n : ℕ, 0 < y n)
    (_h_lim : Filter.Tendsto (fun n => x n / y n) Filter.atTop (nhds c)) :
    True := by
  fail_if_success
    have _ : (∃ X : ℝ, Filter.Tendsto (partialSum x) Filter.atTop (nhds X)) ↔
        (∃ Y : ℝ, Filter.Tendsto (partialSum y) Filter.atTop (nhds Y)) :=
      limit_comparison_test x y c (by assumption) _hx_nonneg _hy_pos _h_lim
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.limit_comparison_test_requires_pos_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_comparison_test_requires_pos_limit

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
