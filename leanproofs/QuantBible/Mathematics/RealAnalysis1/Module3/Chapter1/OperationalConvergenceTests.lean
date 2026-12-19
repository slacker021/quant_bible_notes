-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.StandardComparisonTest
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.GeometricSequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Series
# Target: Corollary: Standard Operational Convergence Tests
# Markdown Proof: [[Proof of Corollary for Standard Convergence Test]]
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

-- Zone 3: Supporting Geometric Series Helpers

/-- For `0 ≤ r < 1`, the partial sums of the geometric series `∑ r ^ k` equal `(1 - r ^ n) / (1 - r)`. -/
lemma partialSum_geom_eq (r : ℝ) (hr_lt : r < 1) (n : ℕ) :
    partialSum (fun k => r ^ k) n = (1 - r ^ n) / (1 - r) := by
  have h_ne : 1 - r ≠ 0 := by linarith
  induction n with
  | zero =>
    simp [partialSum]
  | succ m ih =>
    unfold partialSum at ih ⊢
    rw [Finset.sum_range_succ, ih, pow_succ]
    field_simp [h_ne]
    ring

/-- For `0 ≤ r < 1`, the geometric series `∑ r ^ n` converges. -/
lemma geometric_series_converges {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ S : ℝ, Filter.Tendsto (partialSum (fun k => r ^ k)) Filter.atTop (nhds S) := by
  have h_nonneg : ∀ k : ℕ, 0 ≤ r ^ k := fun k => pow_nonneg hr0 k
  rw [non_negative_series_convergence (fun k => r ^ k) h_nonneg]
  refine ⟨1 / (1 - r), ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [partialSum_geom_eq r hr1 n]
  have h_den : 0 < 1 - r := by linarith
  have h_pow : 0 ≤ r ^ n := pow_nonneg hr0 n
  exact div_le_div_of_nonneg_right (by linarith) h_den.le

/-- For `C ≥ 0` and `0 ≤ r < 1`, the scaled geometric series `∑ C * r ^ n` converges. -/
lemma geometric_series_const_mul_converges {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ S : ℝ, Filter.Tendsto (partialSum (fun k => C * r ^ k)) Filter.atTop (nhds S) := by
  rcases geometric_series_converges hr0 hr1 with ⟨S, hS⟩
  refine ⟨C * S, ?_⟩
  have h_eq : partialSum (fun k => C * r ^ k) = (fun n => C * partialSum (fun k => r ^ k) n) := by
    ext n
    unfold partialSum
    rw [Finset.mul_sum]
  rw [h_eq]
  have _ := hC
  exact hS.const_mul C

-- Zone 4: Corollary 4 — Divergence Test

/--
Contrapositive of the Divergence Test: if the series `∑ x_n` converges to a finite sum `S`,
then its sequence of terms converges to `0`.
-/
theorem series_tendsto_zero_of_converges
    (x : ℕ → ℝ)
    (hx_conv : ∃ S : ℝ, Filter.Tendsto (partialSum x) Filter.atTop (nhds S)) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  rcases hx_conv with ⟨S, hS⟩
  have h_shift : Filter.Tendsto (fun n => partialSum x (n + 1)) Filter.atTop (nhds S) :=
    hS.comp (Filter.tendsto_add_atTop_nat 1)
  have h_sub : Filter.Tendsto (fun n => partialSum x (n + 1) - partialSum x n) Filter.atTop (nhds (S - S)) :=
    h_shift.sub hS
  have h_eq : (fun n => partialSum x (n + 1) - partialSum x n) = x := by
    ext n
    unfold partialSum
    rw [Finset.sum_range_succ]
    ring
  rw [h_eq, sub_self] at h_sub
  exact h_sub

/--
Corollary 4 (Divergence Test):
If `x_n` does not converge to `0`, then the series `∑ x_n` diverges.
-/
theorem operational_divergence_test
    (x : ℕ → ℝ)
    (h_not_zero : ¬ Filter.Tendsto x Filter.atTop (nhds 0)) :
    ¬ ∃ S : ℝ, Filter.Tendsto (partialSum x) Filter.atTop (nhds S) := by
  intro hx_conv
  exact h_not_zero (series_tendsto_zero_of_converges x hx_conv)

-- Zone 5: Corollary 1 — Comparison Test for Absolute Convergence

/--
Corollary 1 (Comparison Test for Absolute Convergence):
If `∑ y_n` converges and there exists `N₀` such that `|x_n| ≤ y_n` for all `n > N₀`,
then `∑ |x_n|` converges (i.e., `∑ x_n` converges absolutely).
-/
theorem comparison_test_abs_conv
    (x y : ℕ → ℝ) (N₀ : ℕ)
    (h_le : ∀ n : ℕ, N₀ < n → |x n| ≤ y n)
    (hy_conv : ∃ Y : ℝ, Filter.Tendsto (partialSum y) Filter.atTop (nhds Y)) :
    ∃ S : ℝ, Filter.Tendsto (partialSum (fun n => |x n|)) Filter.atTop (nhds S) := by
  have h_abs_nonneg : ∀ n : ℕ, 0 ≤ |x n| := fun n => abs_nonneg (x n)
  rw [non_negative_series_convergence (fun n => |x n|) h_abs_nonneg]
  rcases hy_conv with ⟨Y, hY⟩
  have h_tail_y_nonneg : ∀ n : ℕ, N₀ + 1 ≤ n → 0 ≤ partialSum y n - partialSum y (N₀ + 1) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases h_eq : m + 1 = N₀ + 1
      · rw [h_eq]; linarith
      · have hm : N₀ + 1 ≤ m := by omega
        have h_step : 0 ≤ y m := le_trans (abs_nonneg (x m)) (h_le m (by omega))
        have h_ih := ih hm
        unfold partialSum at h_ih ⊢
        rw [Finset.sum_range_succ y m]
        linarith
  have h_tail_y_le : ∀ n : ℕ, N₀ + 1 ≤ n → partialSum y n - partialSum y (N₀ + 1) ≤ Y - partialSum y (N₀ + 1) := by
    intro n hn
    have h_mono_tail : ∀ m : ℕ, n ≤ m → partialSum y n ≤ partialSum y m := by
      intro m hm
      induction m with
      | zero =>
        have : n = 0 := by omega
        subst this; exact le_rfl
      | succ k ih =>
        by_cases h_eq : n = k + 1
        · rw [h_eq]
        · have hnk : n ≤ k := by omega
          have h_step : 0 ≤ y k := le_trans (abs_nonneg (x k)) (h_le k (by omega))
          have h_ih := ih hnk
          unfold partialSum at h_ih ⊢
          rw [Finset.sum_range_succ y k]
          linarith
    have h_ev1 : ∀ᶠ m in Filter.atTop, partialSum y n ≤ partialSum y m :=
      Filter.eventually_atTop.mpr ⟨n, h_mono_tail⟩
    have h_le_Y : partialSum y n ≤ Y := ge_of_tendsto hY h_ev1
    linarith
  have h_M_tail_nonneg : 0 ≤ Y - partialSum y (N₀ + 1) := by
    have := h_tail_y_le (N₀ + 1) le_rfl
    linarith
  let M : ℝ := partialSum (fun k => |x k|) (N₀ + 1) + (Y - partialSum y (N₀ + 1))
  refine ⟨M, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N₀ + 1 ≤ n
  · have h_cmp := partialSum_tail_le (fun k => |x k|) y N₀ h_le n hn
    have h_y_bound := h_tail_y_le n hn
    dsimp [M]
    linarith
  · have h_mono := partialSum_monotone (fun k => |x k|) h_abs_nonneg
    have h_le_base : partialSum (fun k => |x k|) n ≤ partialSum (fun k => |x k|) (N₀ + 1) :=
      h_mono (by omega)
    dsimp [M]
    linarith

-- Zone 6: Corollary 2 — Cauchy's Root Test

/--
Corollary 2 (Cauchy's Root Test, convergence part):
If there exists `r` with `0 < r < 1` and `N` such that `|x_n| ^ (1 / n) ≤ r` for all `n > N`,
then `∑ |x_n|` converges (i.e., `∑ x_n` converges absolutely).
-/
theorem root_test_conv
    (x : ℕ → ℝ) (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ)
    (h_bound : ∀ n : ℕ, N < n → |x n| ^ ((n : ℝ)⁻¹) ≤ r) :
    ∃ S : ℝ, Filter.Tendsto (partialSum (fun n => |x n|)) Filter.atTop (nhds S) := by
  apply comparison_test_abs_conv x (fun n => r ^ n) N
  · intro n hn
    have hn_pos : 0 < n := by omega
    have h_rpow := h_bound n hn
    have h_pow : (|x n| ^ ((n : ℝ)⁻¹)) ^ n ≤ r ^ n :=
      pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg (x n)) _) h_rpow n
    have h_eq : (|x n| ^ ((n : ℝ)⁻¹)) ^ n = |x n| := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg (x n))]
      have h_mul : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne')
      rw [h_mul, Real.rpow_one]
    rwa [h_eq] at h_pow
  · exact geometric_series_converges hr0.le hr1

/--
Corollary 2 (Cauchy's Root Test, divergence part):
If for every `N` there exists `n > N` with `1 < |x_n| ^ (1 / n)`, then `∑ x_n` diverges.
-/
theorem root_test_div
    (x : ℕ → ℝ)
    (h_freq : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ 1 < |x n| ^ ((n : ℝ)⁻¹)) :
    ¬ ∃ S : ℝ, Filter.Tendsto (partialSum x) Filter.atTop (nhds S) := by
  apply operational_divergence_test
  intro h_zero
  rw [Metric.tendsto_atTop] at h_zero
  rcases h_zero 1 (by norm_num) with ⟨N, hN⟩
  rcases h_freq N with ⟨n, hn_gt, h_rpow⟩
  have hn_pos : 0 < n := by omega
  have h_small : |x n| < 1 := by
    simpa [Real.dist_eq] using hN n hn_gt.le
  have h_pow_gt : 1 < (|x n| ^ ((n : ℝ)⁻¹)) ^ n :=
    one_lt_pow₀ h_rpow hn_pos.ne'
  have h_eq : (|x n| ^ ((n : ℝ)⁻¹)) ^ n = |x n| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg (x n))]
    have h_mul : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_pos.ne')
    rw [h_mul, Real.rpow_one]
  rw [h_eq] at h_pow_gt
  linarith

-- Zone 7: Corollary 3 — d'Alembert's Ratio Test

/--
Corollary 3 (d'Alembert's Ratio Test, convergence part):
If `x_n ≠ 0` for all `n > N₀` and `|x_{n+1} / x_n| → α < 1`,
then `∑ |x_n|` converges (i.e., `∑ x_n` converges absolutely).
-/
theorem ratio_test_conv
    (x : ℕ → ℝ) (N₀ : ℕ) (α : ℝ)
    (h_ne : ∀ n : ℕ, N₀ < n → x n ≠ 0)
    (h_lim : Filter.Tendsto (fun n => |x (n + 1) / x n|) Filter.atTop (nhds α))
    (hα : α < 1) :
    ∃ S : ℝ, Filter.Tendsto (partialSum (fun n => |x n|)) Filter.atTop (nhds S) := by
  have hα_nonneg : 0 ≤ α := ge_of_tendsto' h_lim (fun n => abs_nonneg _)
  let r : ℝ := (α + 1) / 2
  have hr_gt_α : α < r := by dsimp [r]; linarith
  have hr_pos : 0 < r := lt_of_le_of_lt hα_nonneg hr_gt_α
  have hr_lt_one : r < 1 := by dsimp [r]; linarith
  have h_ev : ∀ᶠ n in Filter.atTop, |x (n + 1) / x n| < r :=
    h_lim.eventually (gt_mem_nhds hr_gt_α)
  rw [Filter.eventually_atTop] at h_ev
  rcases h_ev with ⟨N₁, hN₁⟩
  let N : ℕ := max (N₀ + 1) N₁
  have h_step : ∀ n : ℕ, N ≤ n → |x (n + 1)| ≤ r * |x n| := by
    intro n hn
    have h_ratio : |x (n + 1) / x n| < r := hN₁ n (le_trans (le_max_right _ _) hn)
    have hx_ne : x n ≠ 0 := h_ne n (by have := le_trans (le_max_left _ _) hn; omega)
    have h_pos : 0 < |x n| := abs_pos.mpr hx_ne
    rw [abs_div, div_lt_iff₀ h_pos] at h_ratio
    linarith
  have h_ind : ∀ n : ℕ, N ≤ n → |x n| ≤ (|x N| / r ^ N) * r ^ n := by
    intro n hn
    induction n with
    | zero =>
      exfalso; have := le_max_left (N₀ + 1) N₁; dsimp [N] at hn; omega
    | succ m ih =>
      by_cases h_eq : m + 1 = N
      · rw [h_eq]
        have hrN : r ^ N ≠ 0 := pow_ne_zero N hr_pos.ne'
        field_simp [hrN]
        exact le_rfl
      · have hm : N ≤ m := by omega
        have h1 := h_step m hm
        have h2 := ih hm
        calc |x (m + 1)|
            ≤ r * |x m| := h1
          _ ≤ r * ((|x N| / r ^ N) * r ^ m) := mul_le_mul_of_nonneg_left h2 hr_pos.le
          _ = (|x N| / r ^ N) * r ^ (m + 1) := by rw [pow_succ]; ring
  let C : ℝ := |x N| / r ^ N
  have hC_nonneg : 0 ≤ C := div_nonneg (abs_nonneg _) (pow_nonneg hr_pos.le N)
  apply comparison_test_abs_conv x (fun n => C * r ^ n) N
  · intro n hn
    exact h_ind n hn.le
  · exact geometric_series_const_mul_converges hC_nonneg hr_pos.le hr_lt_one

/--
Corollary 3 (d'Alembert's Ratio Test, divergence part):
If `x_n ≠ 0` for all `n > N₀` and `|x_{n+1} / x_n| → α > 1`,
then `∑ x_n` diverges.
-/
theorem ratio_test_div
    (x : ℕ → ℝ) (N₀ : ℕ) (α : ℝ)
    (h_ne : ∀ n : ℕ, N₀ < n → x n ≠ 0)
    (h_lim : Filter.Tendsto (fun n => |x (n + 1) / x n|) Filter.atTop (nhds α))
    (hα : 1 < α) :
    ¬ ∃ S : ℝ, Filter.Tendsto (partialSum x) Filter.atTop (nhds S) := by
  apply operational_divergence_test
  intro h_zero
  have h_ev : ∀ᶠ n in Filter.atTop, 1 < |x (n + 1) / x n| :=
    h_lim.eventually (lt_mem_nhds hα)
  rw [Filter.eventually_atTop] at h_ev
  rcases h_ev with ⟨N₁, hN₁⟩
  let N : ℕ := max (N₀ + 1) N₁
  have h_xN_pos : 0 < |x N| := abs_pos.mpr (h_ne N (by have := le_max_left (N₀ + 1) N₁; omega))
  have h_mono : ∀ n : ℕ, N ≤ n → |x N| ≤ |x n| := by
    intro n hn
    induction n with
    | zero =>
      exfalso; have := le_max_left (N₀ + 1) N₁; dsimp [N] at hn; omega
    | succ m ih =>
      by_cases h_eq : m + 1 = N
      · rw [h_eq]
      · have hm : N ≤ m := by omega
        have h_ratio : 1 < |x (m + 1) / x m| := hN₁ m (le_trans (le_max_right _ _) hm)
        have h_pos : 0 < |x m| := abs_pos.mpr (h_ne m (by have := le_trans (le_max_left _ _) hm; omega))
        rw [abs_div, one_lt_div h_pos] at h_ratio
        exact le_trans (ih hm) h_ratio.le
  rw [Metric.tendsto_atTop] at h_zero
  rcases h_zero |x N| h_xN_pos with ⟨N₂, hN₂⟩
  let n : ℕ := max N N₂
  have h_small : |x n| < |x N| := by
    simpa [Real.dist_eq] using hN₂ n (le_max_right _ _)
  have h_big : |x N| ≤ |x n| := h_mono n (le_max_left _ _)
  linarith

-- Zone 8: Non-Vacuity Witness Lemma

/--
Certifies that the premises of `comparison_test_abs_conv`, `root_test_conv`,
and `ratio_test_conv` are jointly satisfiable by `x n = (1 / 2) ^ n`.
-/
lemma operational_convergence_tests_witness :
    ∃ S : ℝ, Filter.Tendsto (partialSum (fun n => |(1 / 2 : ℝ) ^ n|)) Filter.atTop (nhds S) := by
  apply ratio_test_conv (fun n => (1 / 2 : ℝ) ^ n) 0 (1 / 2)
  · intro n _; positivity
  · have h_eq : (fun n => |(1 / 2 : ℝ) ^ (n + 1) / (1 / 2 : ℝ) ^ n|) = fun _ => (1 / 2 : ℝ) := by
      ext n
      rw [pow_succ, mul_div_cancel_left₀ _ (by positivity)]
      norm_num
    rw [h_eq]
    exact tendsto_const_nhds
  · norm_num

-- Zone 9: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.series_tendsto_zero_of_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms series_tendsto_zero_of_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.operational_divergence_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms operational_divergence_test

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.comparison_test_abs_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms comparison_test_abs_conv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.root_test_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms root_test_conv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.root_test_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms root_test_div

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ratio_test_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratio_test_conv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ratio_test_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratio_test_div

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.operational_convergence_tests_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms operational_convergence_tests_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
