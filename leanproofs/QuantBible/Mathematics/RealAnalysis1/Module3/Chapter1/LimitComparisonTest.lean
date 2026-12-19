-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.StandardComparisonTest
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ArithmeticPropertiesOfLimits
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Theorem: Limit Comparison Test
# Markdown Proof: [[Proof of the Limit Comparison Test]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Local Definitions (reuses `partialSum` from NonNegativeSeriesConvergence)

-- Zone 4: Helper Lemmas

/-- Scaling a series by a constant scales its partial sums by the same constant. -/
lemma partialSum_const_mul (k : ℝ) (a : ℕ → ℝ) (m : ℕ) :
    partialSum (fun n => k * a n) m = k * partialSum a m := by
  unfold partialSum
  rw [← Finset.mul_sum]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Limit Comparison Test (Simultaneous Convergence):
Let `∑ x_n` and `∑ y_n` be two series with `x_n ≥ 0` and `y_n > 0` for all `n`.
If `lim (x_n / y_n) = c` with `0 < c`, then `∑ x_n` converges iff `∑ y_n` converges.
-/
theorem limit_comparison_test
    (x y : ℕ → ℝ) (c : ℝ)
    (hc_pos : 0 < c)
    (hx_nonneg : ∀ n : ℕ, 0 ≤ x n)
    (hy_pos : ∀ n : ℕ, 0 < y n)
    (h_lim : Filter.Tendsto (fun n => x n / y n) Filter.atTop (nhds c)) :
    (∃ X : ℝ, Filter.Tendsto (partialSum x) Filter.atTop (nhds X)) ↔
    (∃ Y : ℝ, Filter.Tendsto (partialSum y) Filter.atTop (nhds Y)) := by
  have h_half_pos : 0 < c / 2 := by linarith
  rcases Metric.tendsto_atTop.mp h_lim (c / 2) h_half_pos with ⟨N, hN⟩
  have h_bounds : ∀ n : ℕ, N < n → (c / 2) * y n < x n ∧ x n < (3 * c / 2) * y n := by
    intro n hn
    have h_dist : |x n / y n - c| < c / 2 := by
      have := hN n (le_of_lt hn)
      rwa [Real.dist_eq] at this
    rw [abs_lt] at h_dist
    have hyn : 0 < y n := hy_pos n
    constructor
    · have h1 : c / 2 < x n / y n := by linarith
      exact (lt_div_iff₀ hyn).mp h1
    · have h2 : x n / y n < 3 * c / 2 := by linarith
      exact (div_lt_iff₀ hyn).mp h2
  have hy_nonneg : ∀ n : ℕ, 0 ≤ y n := fun n => le_of_lt (hy_pos n)
  constructor
  · rintro ⟨X, hX⟩
    have h_scale_conv : ∃ T : ℝ, Filter.Tendsto (partialSum (fun n => (2 / c) * x n)) Filter.atTop (nhds T) := by
      refine ⟨(2 / c) * X, ?_⟩
      have h_eq : partialSum (fun n => (2 / c) * x n) = fun m => (2 / c) * partialSum x m := by
        ext m; exact partialSum_const_mul (2 / c) x m
      rw [h_eq]
      exact tendsto_const_nhds.mul hX
    have h_le : ∀ n : ℕ, N < n → y n ≤ (2 / c) * x n := by
      intro n hn
      have h_low : (c / 2) * y n < x n := (h_bounds n hn).1
      have h_2c_pos : 0 < 2 / c := by positivity
      have h_mul : (2 / c) * ((c / 2) * y n) < (2 / c) * x n :=
        mul_lt_mul_of_pos_left h_low h_2c_pos
      have h_simp : (2 / c) * ((c / 2) * y n) = y n := by
        field_simp
      linarith
    exact standard_comparison_test_conv y (fun n => (2 / c) * x n) N hy_nonneg
      (fun n => mul_nonneg (by positivity) (hx_nonneg n)) h_le h_scale_conv
  · rintro ⟨Y, hY⟩
    have h_scale_conv : ∃ T : ℝ, Filter.Tendsto (partialSum (fun n => (3 * c / 2) * y n)) Filter.atTop (nhds T) := by
      refine ⟨(3 * c / 2) * Y, ?_⟩
      have h_eq : partialSum (fun n => (3 * c / 2) * y n) = fun m => (3 * c / 2) * partialSum y m := by
        ext m; exact partialSum_const_mul (3 * c / 2) y m
      rw [h_eq]
      exact tendsto_const_nhds.mul hY
    have h_le : ∀ n : ℕ, N < n → x n ≤ (3 * c / 2) * y n := by
      intro n hn
      exact le_of_lt (h_bounds n hn).2
    exact standard_comparison_test_conv x (fun n => (3 * c / 2) * y n) N hx_nonneg
      (fun n => mul_nonneg (by linarith) (hy_nonneg n)) h_le h_scale_conv

/--
Limit Comparison Test (Simultaneous Divergence):
Contrapositive of `limit_comparison_test`.
-/
theorem limit_comparison_test_div
    (x y : ℕ → ℝ) (c : ℝ)
    (hc_pos : 0 < c)
    (hx_nonneg : ∀ n : ℕ, 0 ≤ x n)
    (hy_pos : ∀ n : ℕ, 0 < y n)
    (h_lim : Filter.Tendsto (fun n => x n / y n) Filter.atTop (nhds c)) :
    (¬ ∃ X : ℝ, Filter.Tendsto (partialSum x) Filter.atTop (nhds X)) ↔
    (¬ ∃ Y : ℝ, Filter.Tendsto (partialSum y) Filter.atTop (nhds Y)) :=
  not_congr (limit_comparison_test x y c hc_pos hx_nonneg hy_pos h_lim)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas

/--
Certifies that the premises of `limit_comparison_test` are jointly satisfiable
by `x n = (1 / 2) ^ n`, `y n = (1 / 2) ^ n`, and `c = 1`.
-/
lemma limit_comparison_test_witness :
    ∃ (x y : ℕ → ℝ) (c : ℝ),
      0 < c ∧
      (∀ n : ℕ, 0 ≤ x n) ∧
      (∀ n : ℕ, 0 < y n) ∧
      Filter.Tendsto (fun n => x n / y n) Filter.atTop (nhds c) ∧
      0 < x 0 := by
  let x : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  refine ⟨x, x, 1, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro n; dsimp [x]; positivity
  · intro n; dsimp [x]; positivity
  · have h_eq : (fun n => x n / x n) = fun _ => (1 : ℝ) := by
      ext n
      have hpos : x n ≠ 0 := ne_of_gt (by dsimp [x]; positivity)
      exact div_self hpos
    rw [h_eq]
    exact tendsto_const_nhds
  · dsimp [x]; norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.limit_comparison_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_comparison_test

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.limit_comparison_test_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_comparison_test_div

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.limit_comparison_test_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms limit_comparison_test_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
