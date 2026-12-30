-- Zone 1: Targeted Imports
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 2
# Target: Second Mean-Value Theorem for Integrals (Bonnet and Weierstrass / du Bois-Reymond forms)
# Markdown Proof: [[Proof of the Second Mean-Value Theorem for Integrals]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 6 (ISBN 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1, using
  Mathlib's `intervalIntegral` with Lebesgue measure `MeasureTheory.volume`. Because Riemann
  integrability implies boundedness on `[a, b]`, the uniform bound hypothesis
  `∃ K : ℝ, 0 ≤ K ∧ ∀ t ∈ Set.Icc a b, |g t| ≤ K` is exposed explicitly alongside
  `IntervalIntegrable g volume a b`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

open MeasureTheory intervalIntegral Filter Topology Finset

-- Zone 4: Private Algebraic Helper Lemmas

/--
Abel's summation by parts identity for 0-indexed finite sums.
-/
private lemma abel_summation_by_parts (a b : ℕ → ℝ) :
    ∀ n : ℕ,
      ∑ k ∈ range (n + 1), a k * b k =
        (∑ j ∈ range (n + 1), a j) * b n +
          ∑ k ∈ range n, (∑ j ∈ range (k + 1), a j) * (b k - b (k + 1))
  | 0 => by
    simp
  | n + 1 => by
    have ih := abel_summation_by_parts a b n
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun k => (∑ j ∈ range (k + 1), a j) * (b k - b (k + 1)))]
    rw [Finset.sum_range_succ a (n + 1)]
    ring

/--
Telescoping sum identity for consecutive differences.
-/
private lemma sum_sub_telescope (b : ℕ → ℝ) :
    ∀ n : ℕ, b n + ∑ k ∈ range n, (b k - b (k + 1)) = b 0
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ]
    linarith [sum_sub_telescope b n]

/--
Abel's inequality for a non-negative decreasing weight sequence `b`.
-/
private lemma abel_inequality
    (a b : ℕ → ℝ)
    (n : ℕ)
    (m M : ℝ)
    (h_b_nonneg : b n ≥ 0)
    (h_b_dec : ∀ k ∈ range n, b (k + 1) ≤ b k)
    (h_A_bounds : ∀ k ∈ range (n + 1), m ≤ ∑ j ∈ range (k + 1), a j ∧ ∑ j ∈ range (k + 1), a j ≤ M) :
    m * b 0 ≤ ∑ k ∈ range (n + 1), a k * b k ∧
      ∑ k ∈ range (n + 1), a k * b k ≤ M * b 0 := by
  have h_sbp := abel_summation_by_parts a b n
  have h_tele := sum_sub_telescope b n
  rw [h_sbp]
  constructor
  · have h_last : m * b n ≤ (∑ j ∈ range (n + 1), a j) * b n :=
      mul_le_mul_of_nonneg_right (h_A_bounds n (Finset.mem_range.mpr (Nat.lt_succ_self n))).1 h_b_nonneg
    have h_sum : ∑ k ∈ range n, m * (b k - b (k + 1)) ≤
        ∑ k ∈ range n, (∑ j ∈ range (k + 1), a j) * (b k - b (k + 1)) := by
      apply Finset.sum_le_sum
      intro k hk
      have h_mem : k ∈ range (n + 1) := Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_range.mp hk) (Nat.lt_succ_self n))
      exact mul_le_mul_of_nonneg_right (h_A_bounds k h_mem).1 (sub_nonneg.mpr (h_b_dec k hk))
    have h_fact : m * b n + ∑ k ∈ range n, m * (b k - b (k + 1)) = m * b 0 := by
      rw [← Finset.mul_sum, ← mul_add, h_tele]
    linarith
  · have h_last : (∑ j ∈ range (n + 1), a j) * b n ≤ M * b n :=
      mul_le_mul_of_nonneg_right (h_A_bounds n (Finset.mem_range.mpr (Nat.lt_succ_self n))).2 h_b_nonneg
    have h_sum : ∑ k ∈ range n, (∑ j ∈ range (k + 1), a j) * (b k - b (k + 1)) ≤
        ∑ k ∈ range n, M * (b k - b (k + 1)) := by
      apply Finset.sum_le_sum
      intro k hk
      have h_mem : k ∈ range (n + 1) := Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_range.mp hk) (Nat.lt_succ_self n))
      exact mul_le_mul_of_nonneg_right (h_A_bounds k h_mem).2 (sub_nonneg.mpr (h_b_dec k hk))
    have h_fact : M * b n + ∑ k ∈ range n, M * (b k - b (k + 1)) = M * b 0 := by
      rw [← Finset.mul_sum, ← mul_add, h_tele]
    linarith

/--
Telescoping identity for consecutive differences of `G` across a partition.
-/
private lemma sum_diff_telescope (G : ℝ → ℝ) (x : ℕ → ℝ) :
    ∀ k : ℕ, ∑ j ∈ range (k + 1), (G (x (j + 1)) - G (x j)) = G (x (k + 1)) - G (x 0)
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, sum_diff_telescope G x k]
    ring

/--
Continuity of the integral accumulation function `G(x) = ∫ t in a..x, g t` on `[a, b]`
when `g` is interval-integrable and uniformly bounded on `[a, b]`.
-/
private lemma accum_continuousOn
    (g : ℝ → ℝ)
    (a b K : ℝ)
    (h_order : a ≤ b)
    (h_K_nonneg : 0 ≤ K)
    (h_int_g : IntervalIntegrable g volume a b)
    (h_bound_g : ∀ t ∈ Set.Icc a b, |g t| ≤ K) :
    ContinuousOn (fun x => ∫ t in a..x, g t) (Set.Icc a b) := by
  have h_lip : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, u ≤ v →
      |(∫ t in a..v, g t) - ∫ t in a..u, g t| ≤ K * (v - u) := by
    intro u hu v hv huv
    have h_int_au : IntervalIntegrable g volume a u :=
      h_int_g.mono_set (by
        rw [Set.uIcc_of_le hu.1, Set.uIcc_of_le h_order]
        exact Set.Icc_subset_Icc_right hu.2)
    have h_int_uv : IntervalIntegrable g volume u v :=
      h_int_g.mono_set (by
        rw [Set.uIcc_of_le huv, Set.uIcc_of_le h_order]
        exact Set.Icc_subset_Icc hu.1 hv.2)
    have h_add : (∫ t in a..v, g t) - ∫ t in a..u, g t = ∫ t in u..v, g t := by
      have := intervalIntegral.integral_add_adjacent_intervals h_int_au h_int_uv
      linarith
    rw [h_add]
    calc
      |∫ t in u..v, g t| = ‖∫ t in u..v, g t‖ := (Real.norm_eq_abs _).symm
      _ ≤ K * |v - u| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [Set.uIoc_of_le huv] at ht
        have ht_mem : t ∈ Set.Icc a b := ⟨le_trans hu.1 (le_of_lt ht.1), le_trans ht.2 hv.2⟩
        rw [Real.norm_eq_abs]
        exact h_bound_g t ht_mem
      _ = K * (v - u) := by rw [abs_of_nonneg (sub_nonneg.mpr huv)]
  rw [Metric.continuousOn_iff]
  intro u hu ε hε
  refine ⟨ε / (K + 1), by positivity, fun v hv hvu => ?_⟩
  rw [Real.dist_eq] at hvu ⊢
  have h_abs : |(∫ t in a..v, g t) - ∫ t in a..u, g t| ≤ K * |v - u| := by
    rcases le_total u v with huv | hvu_le
    · rw [abs_of_nonneg (sub_nonneg.mpr huv)]
      exact h_lip u hu v hv huv
    · rw [abs_sub_comm (∫ t in a..v, g t), abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hvu_le)]
      exact h_lip v hv u hu hvu_le
  have h_lt : K * |v - u| < (K + 1) * (ε / (K + 1)) := by
    have h_K1_pos : 0 < K + 1 := by linarith
    calc
      K * |v - u| ≤ (K + 1) * |v - u| := by nlinarith [abs_nonneg (v - u)]
      _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hvu h_K1_pos
  have h_eq : (K + 1) * (ε / (K + 1)) = ε := by field_simp
  linarith

-- Zone 5: Primary Target Theorems

section Theorem1

/--
Establishes Bonnet's form of the Second Mean-Value Theorem for integrals when `f` is
non-negative and monotonically decreasing on `[a, b]`.
-/
theorem second_mvt_bonnet_antitone
    (f g : ℝ → ℝ)
    (a b K : ℝ)
    (h_order : a < b)
    (h_K_nonneg : 0 ≤ K)
    (h_int_g : IntervalIntegrable g volume a b)
    (h_bound_g : ∀ t ∈ Set.Icc a b, |g t| ≤ K)
    (h_f_anti : AntitoneOn f (Set.Icc a b))
    (h_f_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (h_int_fg : IntervalIntegrable (fun t => f t * g t) volume a b) :
    ∃ ξ ∈ Set.Icc a b, ∫ x in a..b, f x * g x = f a * ∫ x in a..ξ, g x := by
  have h_le : a ≤ b := le_of_lt h_order
  have ha_mem : a ∈ Set.Icc a b := ⟨le_rfl, h_le⟩
  have hb_mem : b ∈ Set.Icc a b := ⟨h_le, le_rfl⟩
  -- Handle the degenerate case f(a) = 0 directly.
  by_cases h_fa_zero : f a = 0
  · refine ⟨a, ha_mem, ?_⟩
    have h_f_zero : ∀ t ∈ Set.Icc a b, f t = 0 := by
      intro t ht
      have h1 : 0 ≤ f t := h_f_nonneg t ht
      have h2 : f t ≤ f a := h_f_anti ha_mem ht ht.1
      linarith
    have h_int_eq : ∫ x in a..b, f x * g x = ∫ x in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le h_le] at hx
      dsimp only
      rw [h_f_zero x hx, zero_mul]
    rw [h_int_eq, intervalIntegral.integral_zero, h_fa_zero, zero_mul]
  -- Now f(a) > 0.
  have h_fa_pos : 0 < f a := lt_of_le_of_ne (h_f_nonneg a ha_mem) (Ne.symm h_fa_zero)
  -- Milestone 1: Define G(x) = ∫ t in a..x, g t and obtain its min m_G and max M_G on [a, b].
  let G : ℝ → ℝ := fun x => ∫ t in a..x, g t
  have h_G_cont : ContinuousOn G (Set.Icc a b) :=
    accum_continuousOn g a b K h_le h_K_nonneg h_int_g h_bound_g
  have h_nonempty : (Set.Icc a b).Nonempty := ⟨a, ha_mem⟩
  obtain ⟨x_min, hx_min_mem, hx_min⟩ := isCompact_Icc.exists_isMinOn h_nonempty h_G_cont
  obtain ⟨x_max, hx_max_mem, hx_max⟩ := isCompact_Icc.exists_isMaxOn h_nonempty h_G_cont
  let m_G := G x_min
  let M_G := G x_max
  have h_m_le : ∀ x ∈ Set.Icc a b, m_G ≤ G x := fun x hx => hx_min hx
  have h_le_M : ∀ x ∈ Set.Icc a b, G x ≤ M_G := fun x hx => hx_max hx
  -- Milestone 2: Uniform partition bounds via Abel's inequality.
  have h_approx : ∀ n : ℕ,
      let N := n + 1
      let x : ℕ → ℝ := fun k => a + (k : ℝ) * (b - a) / (N : ℝ)
      let S := ∑ k ∈ range N, f (x k) * ∫ t in x k..x (k + 1), g t
      m_G * f a ≤ S ∧ S ≤ M_G * f a ∧
        |(∫ t in a..b, f t * g t) - S| ≤ K * (f a - f b) * ((b - a) / (N : ℝ)) := by
    intro n
    set N := n + 1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    let x : ℕ → ℝ := fun k => a + (k : ℝ) * (b - a) / (N : ℝ)
    have hx_0 : x 0 = a := by simp [x]
    have hx_N : x N = b := by
      simp only [x]
      field_simp
      ring
    have hx_step : ∀ k : ℕ, x (k + 1) - x k = (b - a) / (N : ℝ) := by
      intro k
      simp only [x]
      push_cast
      ring
    have hx_mono : ∀ k : ℕ, x k ≤ x (k + 1) := by
      intro k
      have h_pos_step : 0 ≤ (b - a) / (N : ℝ) := div_nonneg (sub_nonneg.mpr h_le) (le_of_lt hN_pos)
      linarith [hx_step k]
    have hx_mem : ∀ k ≤ N, x k ∈ Set.Icc a b := by
      intro k hk
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk_le : (k : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk
      have h_ba_nonneg : 0 ≤ b - a := sub_nonneg.mpr h_le
      constructor
      · simp only [x]
        linarith [div_nonneg (mul_nonneg hk_nonneg h_ba_nonneg) (le_of_lt hN_pos)]
      · simp only [x]
        have : (k : ℝ) * (b - a) / (N : ℝ) ≤ b - a := by
          rw [div_le_iff₀ hN_pos]
          nlinarith
        linarith
    -- Define sequences for Abel's inequality.
    let ak : ℕ → ℝ := fun k => ∫ t in x k..x (k + 1), g t
    let bk : ℕ → ℝ := fun k => f (x k)
    have h_ak_eq : ∀ k < N, ak k = G (x (k + 1)) - G (x k) := by
      intro k hk
      have h1 : x k ∈ Set.Icc a b := hx_mem k (le_of_lt hk)
      have h2 : x (k + 1) ∈ Set.Icc a b := hx_mem (k + 1) hk
      have h_int_1 : IntervalIntegrable g volume a (x k) :=
        h_int_g.mono_set (by rw [Set.uIcc_of_le h1.1, Set.uIcc_of_le h_le]; exact Set.Icc_subset_Icc_right h1.2)
      have h_int_2 : IntervalIntegrable g volume (x k) (x (k + 1)) :=
        h_int_g.mono_set (by rw [Set.uIcc_of_le (hx_mono k), Set.uIcc_of_le h_le]; exact Set.Icc_subset_Icc h1.1 h2.2)
      have := intervalIntegral.integral_add_adjacent_intervals h_int_1 h_int_2
      dsimp only [ak, G]
      linarith
    have h_A_bounds : ∀ k ∈ range (n + 1), m_G ≤ ∑ j ∈ range (k + 1), ak j ∧ ∑ j ∈ range (k + 1), ak j ≤ M_G := by
      intro k hk
      have hk_lt : k < N := Finset.mem_range.mp hk
      have h_sum_eq : ∑ j ∈ range (k + 1), ak j = G (x (k + 1)) := by
        have h_congr : ∑ j ∈ range (k + 1), ak j = ∑ j ∈ range (k + 1), (G (x (j + 1)) - G (x j)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hj_lt : j < N := Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hk_lt
          exact h_ak_eq j hj_lt
        rw [h_congr, sum_diff_telescope G x k, hx_0]
        simp [G]
      rw [h_sum_eq]
      have h_mem : x (k + 1) ∈ Set.Icc a b := hx_mem (k + 1) hk_lt
      exact ⟨h_m_le _ h_mem, h_le_M _ h_mem⟩
    have h_bk_nonneg : bk n ≥ 0 := h_f_nonneg _ (hx_mem n (Nat.le_succ n))
    have h_bk_dec : ∀ k ∈ range n, bk (k + 1) ≤ bk k := by
      intro k hk
      have hk_lt : k < n := Finset.mem_range.mp hk
      exact h_f_anti (hx_mem k (by omega)) (hx_mem (k + 1) (by omega)) (hx_mono k)
    have h_abel := abel_inequality ak bk n m_G M_G h_bk_nonneg h_bk_dec h_A_bounds
    have h_S_eq : ∑ k ∈ range N, f (x k) * ∫ t in x k..x (k + 1), g t = ∑ k ∈ range (n + 1), ak k * bk k := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    have h_bk_0 : bk 0 = f a := by simp [bk, hx_0]
    refine ⟨?_, ?_, ?_⟩
    · rw [h_S_eq, ← h_bk_0]; exact h_abel.1
    · rw [h_S_eq, ← h_bk_0]; exact h_abel.2
    · -- Error bound via interval additivity and monotonicity.
      have h_split : ∫ t in a..b, f t * g t = ∑ k ∈ range N, ∫ t in x k..x (k + 1), f t * g t := by
        rw [← hx_0, ← hx_N]
        symm
        exact intervalIntegral.sum_integral_adjacent_intervals (fun k hk =>
          h_int_fg.mono_set (by
            rw [Set.uIcc_of_le (hx_mono k), Set.uIcc_of_le h_le]
            exact Set.Icc_subset_Icc (hx_mem k (le_of_lt hk)).1 (hx_mem (k + 1) hk).2))
      rw [h_split, ← Finset.sum_sub_distrib]
      calc
        |∑ k ∈ range N, ((∫ t in x k..x (k + 1), f t * g t) - f (x k) * ∫ t in x k..x (k + 1), g t)|
            ≤ ∑ k ∈ range N, |(∫ t in x k..x (k + 1), f t * g t) - f (x k) * ∫ t in x k..x (k + 1), g t| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k ∈ range N, K * (f (x k) - f (x (k + 1))) * ((b - a) / (N : ℝ)) := by
              apply Finset.sum_le_sum
              intro k hk
              have hk_lt : k < N := Finset.mem_range.mp hk
              have h1 : x k ∈ Set.Icc a b := hx_mem k (le_of_lt hk_lt)
              have h2 : x (k + 1) ∈ Set.Icc a b := hx_mem (k + 1) hk_lt
              have h_int_fg_k : IntervalIntegrable (fun t => f t * g t) volume (x k) (x (k + 1)) :=
                h_int_fg.mono_set (by
                  rw [Set.uIcc_of_le (hx_mono k), Set.uIcc_of_le h_le]
                  exact Set.Icc_subset_Icc h1.1 h2.2)
              have h_int_g_k : IntervalIntegrable g volume (x k) (x (k + 1)) :=
                h_int_g.mono_set (by
                  rw [Set.uIcc_of_le (hx_mono k), Set.uIcc_of_le h_le]
                  exact Set.Icc_subset_Icc h1.1 h2.2)
              have h_diff_int : (∫ t in x k..x (k + 1), f t * g t) - f (x k) * ∫ t in x k..x (k + 1), g t =
                  ∫ t in x k..x (k + 1), (f t - f (x k)) * g t := by
                rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub h_int_fg_k (h_int_g_k.const_mul _)]
                apply intervalIntegral.integral_congr
                intro t _
                ring
              rw [h_diff_int]
              calc
                |∫ t in x k..x (k + 1), (f t - f (x k)) * g t|
                    = ‖∫ t in x k..x (k + 1), (f t - f (x k)) * g t‖ := (Real.norm_eq_abs _).symm
                _ ≤ (K * (f (x k) - f (x (k + 1)))) * |x (k + 1) - x k| := by
                      apply intervalIntegral.norm_integral_le_of_norm_le_const
                      intro t ht
                      rw [Set.uIoc_of_le (hx_mono k)] at ht
                      have ht_mem : t ∈ Set.Icc a b := ⟨le_trans h1.1 (le_of_lt ht.1), le_trans ht.2 h2.2⟩
                      have hf_le1 : f t ≤ f (x k) := h_f_anti h1 ht_mem (le_of_lt ht.1)
                      have hf_le2 : f (x (k + 1)) ≤ f t := h_f_anti ht_mem h2 ht.2
                      rw [Real.norm_eq_abs, abs_mul]
                      have h_abs_f : |f t - f (x k)| ≤ f (x k) - f (x (k + 1)) := by
                        rw [abs_of_nonpos (sub_nonpos.mpr hf_le1)]
                        linarith
                      have h_abs_g : |g t| ≤ K := h_bound_g t ht_mem
                      calc
                        |f t - f (x k)| * |g t| ≤ (f (x k) - f (x (k + 1))) * K :=
                          mul_le_mul h_abs_f h_abs_g (abs_nonneg _) (by linarith)
                        _ = K * (f (x k) - f (x (k + 1))) := mul_comm _ _
                _ = K * (f (x k) - f (x (k + 1))) * ((b - a) / (N : ℝ)) := by
                      rw [hx_step k, abs_of_nonneg (div_nonneg (sub_nonneg.mpr h_le) (le_of_lt hN_pos))]
        _ = K * (∑ k ∈ range N, (f (x k) - f (x (k + 1)))) * ((b - a) / (N : ℝ)) := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
        _ = K * (f a - f b) * ((b - a) / (N : ℝ)) := by
              have h_tele : ∑ k ∈ range N, (f (x k) - f (x (k + 1))) = f (x 0) - f (x N) := by
                have := sum_diff_telescope (fun t => -f t) x n
                simp only [sub_neg_eq_add] at this
                have h_eq : ∑ k ∈ range N, (f (x k) - f (x (k + 1))) =
                    ∑ k ∈ range (n + 1), (-f (x (k + 1)) - -f (x k)) := by
                  apply Finset.sum_congr rfl; intro k _; ring
                rw [h_eq, sum_diff_telescope (fun t => -f t) x n]
                ring
              rw [h_tele, hx_0, hx_N]
  -- Milestone 3: Pass to the limit as n → ∞ to obtain m_G * f(a) ≤ ∫ f*g ≤ M_G * f(a).
  have h_bound_int : m_G * f a ≤ ∫ t in a..b, f t * g t ∧ ∫ t in a..b, f t * g t ≤ M_G * f a := by
    have h_tendsto_zero : Tendsto (fun n : ℕ => K * (f a - f b) * ((b - a) / ((n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      have h_inv : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h_eq : (fun n : ℕ => K * (f a - f b) * ((b - a) / ((n + 1 : ℕ) : ℝ))) =
          fun n : ℕ => (K * (f a - f b) * (b - a)) * ((1 : ℝ) / ((n : ℝ) + 1)) := by
        ext n; push_cast; ring
      rw [h_eq]
      simpa using h_inv.const_mul (K * (f a - f b) * (b - a))
    constructor
    · by_contra h_lt
      push Not at h_lt
      set ε := m_G * f a - ∫ t in a..b, f t * g t
      have hε : 0 < ε := by linarith
      obtain ⟨n, hn⟩ := (h_tendsto_zero.eventually (gt_mem_nhds hε)).exists
      have h_app := h_approx n
      have h_abs := abs_le.mp h_app.2.2
      linarith [h_app.1, h_abs.1]
    · by_contra h_lt
      push Not at h_lt
      set ε := (∫ t in a..b, f t * g t) - M_G * f a
      have hε : 0 < ε := by linarith
      obtain ⟨n, hn⟩ := (h_tendsto_zero.eventually (gt_mem_nhds hε)).exists
      have h_app := h_approx n
      have h_abs := abs_le.mp h_app.2.2
      linarith [h_app.2.1, h_abs.2]
  -- Milestone 4: Apply the Intermediate Value Theorem to G on [a, b].
  set y := (∫ t in a..b, f t * g t) / f a
  have hy_mem : y ∈ Set.Icc m_G M_G := by
    constructor
    · rw [le_div_iff₀ h_fa_pos]; exact h_bound_int.1
    · rw [div_le_iff₀ h_fa_pos]; exact h_bound_int.2
  have h_ivt : y ∈ G '' Set.Icc a b := by
    rcases le_total x_min x_max with h_mm | h_mm
    · have h_sub : Set.Icc x_min x_max ⊆ Set.Icc a b := Set.Icc_subset_Icc hx_min_mem.1 hx_max_mem.2
      have h_mem_img := intermediate_value_Icc h_mm (h_G_cont.mono h_sub) hy_mem
      exact Set.image_mono h_sub h_mem_img
    · have h_sub : Set.Icc x_max x_min ⊆ Set.Icc a b := Set.Icc_subset_Icc hx_max_mem.1 hx_min_mem.2
      have h_mem_img := intermediate_value_Icc' h_mm (h_G_cont.mono h_sub) hy_mem
      exact Set.image_mono h_sub h_mem_img
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := h_ivt
  refine ⟨ξ, hξ_mem, ?_⟩
  have h_Gξ : ∫ x in a..ξ, g x = (∫ t in a..b, f t * g t) / f a := hξ_eq
  rw [h_Gξ]
  field_simp

end Theorem1

section Theorem2

/--
Establishes Bonnet's form of the Second Mean-Value Theorem for integrals when `f` is
non-negative and monotonically increasing on `[a, b]`, via reflection from Theorem 1.
-/
theorem second_mvt_bonnet_monotone
    (f g : ℝ → ℝ)
    (a b K : ℝ)
    (h_order : a < b)
    (h_K_nonneg : 0 ≤ K)
    (h_int_g : IntervalIntegrable g volume a b)
    (h_bound_g : ∀ t ∈ Set.Icc a b, |g t| ≤ K)
    (h_f_mono : MonotoneOn f (Set.Icc a b))
    (h_f_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (h_int_fg : IntervalIntegrable (fun t => f t * g t) volume a b) :
    ∃ ξ ∈ Set.Icc a b, ∫ x in a..b, f x * g x = f b * ∫ x in ξ..b, g x := by
  let f_tilde : ℝ → ℝ := fun t => f (a + b - t)
  let g_tilde : ℝ → ℝ := fun t => g (a + b - t)
  have h_refl_mem : ∀ t ∈ Set.Icc a b, a + b - t ∈ Set.Icc a b := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h_int_g_tilde : IntervalIntegrable g_tilde volume a b := by
    have h_comp := (h_int_g.comp_sub_left (a + b)).symm
    simpa [g_tilde] using h_comp
  have h_int_fg_tilde : IntervalIntegrable (fun t => f_tilde t * g_tilde t) volume a b := by
    have h_comp := (h_int_fg.comp_sub_left (a + b)).symm
    simpa [f_tilde, g_tilde] using h_comp
  have h_bound_g_tilde : ∀ t ∈ Set.Icc a b, |g_tilde t| ≤ K :=
    fun t ht => h_bound_g (a + b - t) (h_refl_mem t ht)
  have h_f_tilde_anti : AntitoneOn f_tilde (Set.Icc a b) := by
    intro t₁ ht₁ t₂ ht₂ h12
    exact h_f_mono (h_refl_mem t₂ ht₂) (h_refl_mem t₁ ht₁) (by linarith)
  have h_f_tilde_nonneg : ∀ t ∈ Set.Icc a b, 0 ≤ f_tilde t :=
    fun t ht => h_f_nonneg (a + b - t) (h_refl_mem t ht)
  obtain ⟨η, hη_mem, hη_eq⟩ :=
    second_mvt_bonnet_antitone f_tilde g_tilde a b K h_order h_K_nonneg
      h_int_g_tilde h_bound_g_tilde h_f_tilde_anti h_f_tilde_nonneg h_int_fg_tilde
  refine ⟨a + b - η, h_refl_mem η hη_mem, ?_⟩
  have h_lhs : ∫ t in a..b, f_tilde t * g_tilde t = ∫ x in a..b, f x * g x := by
    have := intervalIntegral.integral_comp_sub_left (fun x => f x * g x) (a + b) (a := a) (b := b)
    simpa [f_tilde, g_tilde] using this
  have h_rhs : ∫ t in a..η, g_tilde t = ∫ x in (a + b - η)..b, g x := by
    have := intervalIntegral.integral_comp_sub_left g (a + b) (a := a) (b := η)
    simp [g_tilde]
  have h_fa : f_tilde a = f b := by simp [f_tilde]
  rw [← h_lhs, hη_eq, h_fa, h_rhs]

/--
Establishes the Weierstrass / du Bois-Reymond form of the Second Mean-Value Theorem
for integrals for a general monotonically decreasing function `f` (not necessarily non-negative).
-/
theorem second_mvt_weierstrass_antitone
    (f g : ℝ → ℝ)
    (a b K : ℝ)
    (h_order : a < b)
    (h_K_nonneg : 0 ≤ K)
    (h_int_g : IntervalIntegrable g volume a b)
    (h_bound_g : ∀ t ∈ Set.Icc a b, |g t| ≤ K)
    (h_f_anti : AntitoneOn f (Set.Icc a b))
    (h_int_fg : IntervalIntegrable (fun t => f t * g t) volume a b) :
    ∃ ξ ∈ Set.Icc a b,
      ∫ x in a..b, f x * g x = f a * (∫ x in a..ξ, g x) + f b * (∫ x in ξ..b, g x) := by
  let h : ℝ → ℝ := fun x => f x - f b
  have h_le : a ≤ b := le_of_lt h_order
  have hb_mem : b ∈ Set.Icc a b := ⟨h_le, le_rfl⟩
  have h_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ h x := fun x hx =>
    sub_nonneg.mpr (h_f_anti hx hb_mem hx.2)
  have h_anti : AntitoneOn h (Set.Icc a b) := fun x₁ hx₁ x₂ hx₂ h12 =>
    sub_le_sub_right (h_f_anti hx₁ hx₂ h12) (f b)
  have h_int_hg : IntervalIntegrable (fun t => h t * g t) volume a b := by
    have h_eq : (fun t => h t * g t) = fun t => f t * g t - f b * g t := by
      ext t; dsimp [h]; ring
    rw [h_eq]
    exact h_int_fg.sub (h_int_g.const_mul (f b))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    second_mvt_bonnet_antitone h g a b K h_order h_K_nonneg
      h_int_g h_bound_g h_anti h_nonneg h_int_hg
  refine ⟨ξ, hξ_mem, ?_⟩
  have h_lhs : ∫ t in a..b, h t * g t = (∫ t in a..b, f t * g t) - f b * ∫ t in a..b, g t := by
    have h_eq : (fun t => h t * g t) = fun t => f t * g t - f b * g t := by
      ext t; dsimp [h]; ring
    rw [h_eq, intervalIntegral.integral_sub h_int_fg (h_int_g.const_mul (f b)),
      intervalIntegral.integral_const_mul]
  have h_int_aξ : IntervalIntegrable g volume a ξ :=
    h_int_g.mono_set (by rw [Set.uIcc_of_le hξ_mem.1, Set.uIcc_of_le h_le]; exact Set.Icc_subset_Icc_right hξ_mem.2)
  have h_int_ξb : IntervalIntegrable g volume ξ b :=
    h_int_g.mono_set (by rw [Set.uIcc_of_le hξ_mem.2, Set.uIcc_of_le h_le]; exact Set.Icc_subset_Icc_left hξ_mem.1)
  have h_add : ∫ x in a..b, g x = (∫ x in a..ξ, g x) + ∫ x in ξ..b, g x :=
    (intervalIntegral.integral_add_adjacent_intervals h_int_aξ h_int_ξb).symm
  dsimp only [h] at hξ_eq h_lhs
  rw [h_add, mul_add] at h_lhs
  rw [sub_mul] at hξ_eq
  rw [h_lhs] at hξ_eq
  change ∫ t in a..b, f t * g t = f a * (∫ x in a..ξ, g x) + f b * (∫ x in ξ..b, g x)
  rw [sub_eq_iff_eq_add] at hξ_eq
  rw [hξ_eq]
  ring

/--
Establishes the Weierstrass / du Bois-Reymond form of the Second Mean-Value Theorem
for integrals for a general monotonically increasing function `f` (not necessarily non-negative).
-/
theorem second_mvt_weierstrass_monotone
    (f g : ℝ → ℝ)
    (a b K : ℝ)
    (h_order : a < b)
    (h_K_nonneg : 0 ≤ K)
    (h_int_g : IntervalIntegrable g volume a b)
    (h_bound_g : ∀ t ∈ Set.Icc a b, |g t| ≤ K)
    (h_f_mono : MonotoneOn f (Set.Icc a b))
    (h_int_fg : IntervalIntegrable (fun t => f t * g t) volume a b) :
    ∃ ξ ∈ Set.Icc a b,
      ∫ x in a..b, f x * g x = f a * (∫ x in a..ξ, g x) + f b * (∫ x in ξ..b, g x) := by
  let k : ℝ → ℝ := fun x => f b - f x
  have h_le : a ≤ b := le_of_lt h_order
  have hb_mem : b ∈ Set.Icc a b := ⟨h_le, le_rfl⟩
  have h_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ k x := fun x hx =>
    sub_nonneg.mpr (h_f_mono hx hb_mem hx.2)
  have h_anti : AntitoneOn k (Set.Icc a b) := fun x₁ hx₁ x₂ hx₂ h12 =>
    sub_le_sub_left (h_f_mono hx₁ hx₂ h12) (f b)
  have h_int_kg : IntervalIntegrable (fun t => k t * g t) volume a b := by
    have h_eq : (fun t => k t * g t) = fun t => f b * g t - f t * g t := by
      ext t; dsimp [k]; ring
    rw [h_eq]
    exact (h_int_g.const_mul (f b)).sub h_int_fg
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    second_mvt_bonnet_antitone k g a b K h_order h_K_nonneg
      h_int_g h_bound_g h_anti h_nonneg h_int_kg
  refine ⟨ξ, hξ_mem, ?_⟩
  have h_lhs : ∫ t in a..b, k t * g t = f b * (∫ t in a..b, g t) - ∫ t in a..b, f t * g t := by
    have h_eq : (fun t => k t * g t) = fun t => f b * g t - f t * g t := by
      ext t; dsimp [k]; ring
    rw [h_eq, intervalIntegral.integral_sub (h_int_g.const_mul (f b)) h_int_fg,
      intervalIntegral.integral_const_mul]
  have h_int_aξ : IntervalIntegrable g volume a ξ :=
    h_int_g.mono_set (by rw [Set.uIcc_of_le hξ_mem.1, Set.uIcc_of_le h_le]; exact Set.Icc_subset_Icc_right hξ_mem.2)
  have h_int_ξb : IntervalIntegrable g volume ξ b :=
    h_int_g.mono_set (by rw [Set.uIcc_of_le hξ_mem.2, Set.uIcc_of_le h_le]; exact Set.Icc_subset_Icc_left hξ_mem.1)
  have h_add : ∫ x in a..b, g x = (∫ x in a..ξ, g x) + ∫ x in ξ..b, g x :=
    (intervalIntegral.integral_add_adjacent_intervals h_int_aξ h_int_ξb).symm
  dsimp only [k] at hξ_eq h_lhs
  rw [h_add, mul_add] at h_lhs
  rw [sub_mul] at hξ_eq
  rw [h_lhs] at hξ_eq
  change ∫ t in a..b, f t * g t = f a * (∫ x in a..ξ, g x) + f b * (∫ x in ξ..b, g x)
  have h_eq : ∫ t in a..b, f t * g t =
      ((f b * ∫ x in a..ξ, g x) + f b * ∫ x in ξ..b, g x) -
        ((f b * ∫ x in a..ξ, g x) - f a * ∫ x in a..ξ, g x) := by
    rw [← hξ_eq]; ring
  rw [h_eq]
  ring

end Theorem2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `second_mvt_weierstrass_monotone` are jointly satisfiable
by non-constant functions over a non-empty closed interval.
-/
lemma second_mvt_witness :
    ∃ (f g : ℝ → ℝ) (a b K : ℝ),
      a < b ∧
      0 ≤ K ∧
      IntervalIntegrable g volume a b ∧
      (∀ t ∈ Set.Icc a b, |g t| ≤ K) ∧
      MonotoneOn f (Set.Icc a b) ∧
      IntervalIntegrable (fun t => f t * g t) volume a b ∧
      (Set.Icc a b).Nonempty ∧
      (∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨id, fun _ => 1, 0, 1, 1, by norm_num, by norm_num,
    intervalIntegrable_const, ?_, ?_, ?_, ?_, ?_⟩
  · intro t _; norm_num
  · intro x _ y _ hxy; exact hxy
  · exact continuous_id.mul continuous_const |>.intervalIntegrable 0 1
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.second_mvt_bonnet_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_mvt_bonnet_antitone

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.second_mvt_bonnet_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_mvt_bonnet_monotone

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.second_mvt_weierstrass_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_mvt_weierstrass_antitone

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.second_mvt_weierstrass_monotone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_mvt_weierstrass_monotone

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.second_mvt_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_mvt_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2
