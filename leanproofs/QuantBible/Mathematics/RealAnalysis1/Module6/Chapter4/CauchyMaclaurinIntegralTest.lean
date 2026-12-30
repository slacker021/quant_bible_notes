import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Theorem: Cauchy-Maclaurin Integral Test, Remainder Bounds, and Euler-Mascheroni Constant
# Markdown Proof: [[Proof of the Cauchy-Maclaurin Integral Test and Series Remainder Bounds]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022; Rudin, *PMA*, 3rd ed., 1976, Theorem 6.17
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  In Part 2 (Euler-Mascheroni constant), the limit satisfies `0 ≤ γ ≤ 1` directly from
  the monotone convergence theorem on `0 < d_n ≤ 1`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter Topology MeasureTheory intervalIntegral

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes the unit-subinterval integral sandwich inequality for a continuous,
non-increasing function on `[1, ∞)`.
-/
private lemma unit_interval_sandwich
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f (Set.Ici 1))
    (h_anti : AntitoneOn f (Set.Ici 1))
    (k : ℕ)
    (hk : 1 ≤ k) :
    f (k + 1) ≤ ∫ x in (k : ℝ)..(k + 1 : ℝ), f x ∧
      ∫ x in (k : ℝ)..(k + 1 : ℝ), f x ≤ f k := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h_le : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
  have h_sub : Set.uIcc (k : ℝ) ((k : ℝ) + 1) ⊆ Set.Ici 1 := by
    rw [Set.uIcc_of_le h_le]
    intro x hx
    exact le_trans hk_real hx.1
  have h_int : IntervalIntegrable f volume (k : ℝ) ((k : ℝ) + 1) :=
    (h_cont.mono h_sub).intervalIntegrable
  have h_const_lo :
      IntervalIntegrable (fun _ : ℝ => f ((k : ℝ) + 1)) volume (k : ℝ) ((k : ℝ) + 1) :=
    intervalIntegrable_const
  have h_const_hi : IntervalIntegrable (fun _ : ℝ => f (k : ℝ)) volume (k : ℝ) ((k : ℝ) + 1) :=
    intervalIntegrable_const
  constructor
  · have h_bound : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), f ((k : ℝ) + 1) ≤ f x := by
      intro x hx
      exact h_anti (le_trans hk_real hx.1) (le_trans hk_real h_le) hx.2
    have h_mono := integral_mono_on h_le h_const_lo h_int h_bound
    simpa [intervalIntegral.integral_const] using h_mono
  · have h_bound : ∀ x ∈ Set.Icc (k : ℝ) ((k : ℝ) + 1), f x ≤ f (k : ℝ) := by
      intro x hx
      exact h_anti hk_real (le_trans hk_real hx.1) hx.1
    have h_mono := integral_mono_on h_le h_int h_const_hi h_bound
    simpa [intervalIntegral.integral_const] using h_mono

/--
Sums the unit-interval integrals from `1` to `n` using interval additivity.
-/
private lemma sum_unit_integrals_eq
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f (Set.Ici 1))
    (n : ℕ) :
    ∑ k ∈ Finset.range n, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), f x =
      ∫ x in (1 : ℝ)..((n + 1 : ℕ) : ℝ), f x := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : IntervalIntegrable f volume (1 : ℝ) ((m + 1 : ℕ) : ℝ) := by
      apply (h_cont.mono _).intervalIntegrable
      rw [Set.uIcc_of_le (by exact_mod_cast (Nat.succ_pos m))]
      intro x hx
      exact hx.1
    have h2 : IntervalIntegrable f volume ((m + 1 : ℕ) : ℝ) ((m + 2 : ℕ) : ℝ) := by
      apply (h_cont.mono _).intervalIntegrable
      rw [Set.uIcc_of_le (by exact_mod_cast (Nat.le_succ (m + 1)))]
      intro x hx
      exact le_trans (by exact_mod_cast (Nat.succ_pos m)) hx.1
    exact intervalIntegral.integral_add_adjacent_intervals h1 h2

/--
Sums unit-interval integrals from `a` to `a + m`.
-/
private lemma sum_unit_integrals_shift
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f (Set.Ici 1))
    (a m : ℕ)
    (ha : 1 ≤ a) :
    ∑ k ∈ Finset.range m, ∫ x in ((a + k : ℕ) : ℝ)..((a + k + 1 : ℕ) : ℝ), f x =
      ∫ x in (a : ℝ)..((a + m : ℕ) : ℝ), f x := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have h_a_le : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have h1 : IntervalIntegrable f volume (a : ℝ) ((a + j : ℕ) : ℝ) := by
      apply (h_cont.mono _).intervalIntegrable
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_add_right a j)]
      intro x hx
      exact le_trans h_a_le hx.1
    have h2 : IntervalIntegrable f volume ((a + j : ℕ) : ℝ) ((a + j + 1 : ℕ) : ℝ) := by
      apply (h_cont.mono _).intervalIntegrable
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ (a + j))]
      intro x hx
      exact le_trans h_a_le (le_trans (by exact_mod_cast Nat.le_add_right a j) hx.1)
    have h_add := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have h_eq : ((a + (j + 1) : ℕ) : ℝ) = ((a + j + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h_eq]
    exact h_add

-- Zone 5: Primary Target Theorems

section Part1

/--
Establishes the fundamental finite sandwich bound between the partial integral
and the partial sum of a continuous, non-increasing, non-negative function on `[1, ∞)`.
-/
theorem partial_sum_integral_sandwich
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f (Set.Ici 1))
    (h_anti : AntitoneOn f (Set.Ici 1))
    (h_nonneg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ f x)
    (n : ℕ)
    (hn : 2 ≤ n) :
    ∫ x in (1 : ℝ)..(n : ℝ), f x ≤ ∑ k ∈ Finset.range n, f (k + 1) ∧
      ∑ k ∈ Finset.range n, f (k + 1) ≤ (∫ x in (1 : ℝ)..(n : ℝ), f x) + f 1 := by
  set m := n - 1 with hm_def
  have hn_eq : n = m + 1 := by omega
  have h_sum_int :
      ∑ k ∈ Finset.range m, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), f x =
        ∫ x in (1 : ℝ)..(n : ℝ), f x := by
    have h := sum_unit_integrals_eq f h_cont m
    rwa [← hn_eq] at h
  have h_lo_sum :
      ∑ k ∈ Finset.range m, f ((k + 1 : ℕ) + 1) ≤
        ∑ k ∈ Finset.range m, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), f x := by
    apply Finset.sum_le_sum
    intro k _
    have hs := (unit_interval_sandwich f h_cont h_anti (k + 1) (Nat.succ_pos k)).1
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact hs
  have h_hi_sum :
      ∑ k ∈ Finset.range m, ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), f x ≤
        ∑ k ∈ Finset.range m, f ((k + 1 : ℕ) : ℝ) := by
    apply Finset.sum_le_sum
    intro k _
    have hs := (unit_interval_sandwich f h_cont h_anti (k + 1) (Nat.succ_pos k)).2
    have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact hs
  have h_left_id :
      ∑ k ∈ Finset.range n, f (k + 1) =
        f 1 + ∑ k ∈ Finset.range m, f ((k + 1 : ℕ) + 1) := by
    rw [hn_eq, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Nat.cast_add, Nat.cast_one]
    ring
  have h_right_id :
      ∑ k ∈ Finset.range n, f (k + 1) =
        (∑ k ∈ Finset.range m, f ((k + 1 : ℕ) : ℝ)) + f n := by
    rw [hn_eq, Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
  have h_fn_nonneg : 0 ≤ f n :=
    h_nonneg n (Set.mem_Ici.mpr (by exact_mod_cast (by omega : 1 ≤ n)))
  constructor
  · linarith [h_sum_int, h_hi_sum, h_right_id, h_fn_nonneg]
  · linarith [h_sum_int, h_lo_sum, h_left_id]

/--
Establishes the Cauchy-Maclaurin Integral Test: for a continuous, non-increasing,
non-negative function `f` on `[1, ∞)`, the series `∑ f(n + 1)` converges if and only if
the improper integral `∫₁^∞ f(x) dx` converges to a finite limit.
-/
theorem cauchy_maclaurin_integral_test
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f (Set.Ici 1))
    (h_anti : AntitoneOn f (Set.Ici 1))
    (h_nonneg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ f x) :
    Summable (fun n : ℕ => f (n + 1)) ↔
      ∃ I : ℝ, Tendsto (fun B : ℝ => ∫ x in (1 : ℝ)..B, f x) atTop (𝓝 I) := by
  have h_F_mono : MonotoneOn (fun B : ℝ => ∫ x in (1 : ℝ)..B, f x) (Set.Ici 1) := by
    intro a ha b hb hab
    have h1 : IntervalIntegrable f volume (1 : ℝ) a := by
      apply (h_cont.mono _).intervalIntegrable
      rw [Set.uIcc_of_le ha]; exact fun x hx => hx.1
    have h2 : IntervalIntegrable f volume a b := by
      apply (h_cont.mono _).intervalIntegrable
      rw [Set.uIcc_of_le hab]; exact fun x hx => le_trans ha hx.1
    have h_add := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have h_nn : 0 ≤ ∫ x in a..b, f x :=
      intervalIntegral.integral_nonneg hab (fun x hx => h_nonneg x (le_trans ha hx.1))
    linarith
  constructor
  · intro h_summable
    set S := ∑' n : ℕ, f (n + 1)
    have h_bdd_Ici : BddAbove ((fun B : ℝ => ∫ x in (1 : ℝ)..B, f x) '' Set.Ici 1) := by
      refine ⟨S, ?_⟩
      rintro _ ⟨B, hB, rfl⟩
      obtain ⟨n, hn⟩ := exists_nat_ge (max B 2)
      have hB_le_n : B ≤ (n : ℝ) := le_trans (le_max_left B 2) hn
      have hn2 : 2 ≤ n := by
        have : (2 : ℝ) ≤ (n : ℝ) := le_trans (le_max_right B 2) hn
        exact_mod_cast this
      have h_mono := h_F_mono hB (le_trans hB hB_le_n) hB_le_n
      have h_sand := (partial_sum_integral_sandwich f h_cont h_anti h_nonneg n hn2).1
      have h_part_le : ∑ k ∈ Finset.range n, f (k + 1) ≤ S :=
        h_summable.sum_le_tsum (Finset.range n)
          (fun k _ => h_nonneg (k + 1) (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])))
      exact le_trans (le_trans h_mono h_sand) h_part_le
    refine ⟨sSup ((fun B : ℝ => ∫ x in (1 : ℝ)..B, f x) '' Set.Ici 1), ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_ne : ((fun B : ℝ => ∫ x in (1 : ℝ)..B, f x) '' Set.Ici 1).Nonempty :=
      ⟨∫ x in (1 : ℝ)..(1 : ℝ), f x, 1, Set.mem_Ici.mpr le_rfl, rfl⟩
    have h_lt : sSup ((fun B : ℝ => ∫ x in (1 : ℝ)..B, f x) '' Set.Ici 1) - ε <
        sSup ((fun B : ℝ => ∫ x in (1 : ℝ)..B, f x) '' Set.Ici 1) := by linarith
    obtain ⟨_, ⟨B₀, hB₀, rfl⟩, h_gt⟩ := exists_lt_of_lt_csSup h_ne h_lt
    refine ⟨B₀, fun B hB => ?_⟩
    have hB1 : 1 ≤ B := le_trans hB₀ hB
    have h_le : ∫ x in (1 : ℝ)..B, f x ≤
        sSup ((fun B : ℝ => ∫ x in (1 : ℝ)..B, f x) '' Set.Ici 1) :=
      le_csSup h_bdd_Ici ⟨B, hB1, rfl⟩
    have h_ge : ∫ x in (1 : ℝ)..B₀, f x ≤ ∫ x in (1 : ℝ)..B, f x :=
      h_F_mono hB₀ hB1 hB
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  · rintro ⟨I, hI⟩
    have h_I_ge : ∀ n : ℕ, 1 ≤ n → ∫ x in (1 : ℝ)..(n : ℝ), f x ≤ I := by
      intro n hn
      have h_ev : ∀ᶠ B : ℝ in atTop, ∫ x in (1 : ℝ)..(n : ℝ), f x ≤ ∫ x in (1 : ℝ)..B, f x := by
        filter_upwards [eventually_ge_atTop (n : ℝ)] with B hB
        exact h_F_mono (Set.mem_Ici.mpr (by exact_mod_cast hn))
          (Set.mem_Ici.mpr (le_trans (by exact_mod_cast hn) hB)) hB
      exact ge_of_tendsto hI h_ev
    apply summable_of_sum_range_le (c := I + f 1)
    · intro n
      exact h_nonneg (n + 1) (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    · intro n
      by_cases hn : 2 ≤ n
      · have h_sand := (partial_sum_integral_sandwich f h_cont h_anti h_nonneg n hn).2
        have h_le_I := h_I_ge n (by omega)
        linarith
      · have hn_le : n ≤ 2 := by omega
        have h_mono : ∑ k ∈ Finset.range n, f (k + 1) ≤ ∑ k ∈ Finset.range 2, f (k + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn_le)
            (fun k _ _ => h_nonneg (k + 1)
              (Set.mem_Ici.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])))
        have h_sand2 := (partial_sum_integral_sandwich f h_cont h_anti h_nonneg 2 le_rfl).2
        have h_le_I2 := h_I_ge 2 (by norm_num)
        linarith

end Part1

section Part2

/--
Establishes the sharp integral remainder bounds for a convergent series generated
by a continuous, non-increasing, non-negative function on `[1, ∞)`.
-/
theorem cauchy_maclaurin_remainder_bounds
    (f : ℝ → ℝ)
    (h_cont : ContinuousOn f (Set.Ici 1))
    (h_anti : AntitoneOn f (Set.Ici 1))
    (_h_nonneg : ∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ f x)
    (h_summable : Summable (fun n : ℕ => f (n + 1)))
    (N : ℕ)
    (hN : 1 ≤ N)
    (I_lo I_hi : ℝ)
    (h_lo : Tendsto (fun M : ℕ => ∫ x in ((N + 1 : ℕ) : ℝ)..((N + 1 + M : ℕ) : ℝ), f x)
      atTop (𝓝 I_lo))
    (h_hi : Tendsto (fun M : ℕ => ∫ x in (N : ℝ)..((N + M : ℕ) : ℝ), f x)
      atTop (𝓝 I_hi)) :
    I_lo ≤ ∑' k : ℕ, f (N + 1 + k) ∧ ∑' k : ℕ, f (N + 1 + k) ≤ I_hi := by
  have h_shift_summable : Summable (fun k : ℕ => f (N + 1 + k)) := by
    have h := (summable_nat_add_iff N).mpr h_summable
    convert h using 1
    ext k; congr 1; push_cast; ring
  have h_tsum_tendsto :
      Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, f (N + 1 + k))
        atTop (𝓝 (∑' k : ℕ, f (N + 1 + k))) :=
    h_shift_summable.hasSum.tendsto_sum_nat
  constructor
  · apply le_of_tendsto_of_tendsto h_lo h_tsum_tendsto
    filter_upwards with M
    have h_int_eq := sum_unit_integrals_shift f h_cont (N + 1) M (by omega)
    rw [← h_int_eq]
    apply Finset.sum_le_sum
    intro k _
    have hs := (unit_interval_sandwich f h_cont h_anti (N + 1 + k) (by omega)).2
    have hcast : ((N + 1 + k + 1 : ℕ) : ℝ) = ((N + 1 + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have harg : (N : ℝ) + 1 + (k : ℝ) = ((N + 1 + k : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, harg]
    exact hs
  · apply le_of_tendsto_of_tendsto h_tsum_tendsto h_hi
    filter_upwards with M
    have h_int_eq := sum_unit_integrals_shift f h_cont N M hN
    rw [← h_int_eq]
    apply Finset.sum_le_sum
    intro k _
    have hs := (unit_interval_sandwich f h_cont h_anti (N + k) (by omega)).1
    have hcast1 : (N : ℝ) + 1 + (k : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have hcast2 : ((N + k + 1 : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hcast1, hcast2]
    exact hs

/--
Establishes the existence of the Euler-Mascheroni constant `γ ∈ [0, 1]` as the limit
of the strictly decreasing sequence `d_n = (∑_{k=1}^n 1/k) - ln n`.
-/
theorem euler_mascheroni_exists :
    ∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧
      Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1)) - Real.log n)
        atTop (𝓝 γ) := by
  let d : ℕ → ℝ := fun n => (∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1)) - Real.log n
  have h_log_int : ∀ a b : ℝ, 0 < a → 0 < b →
      ∫ x in a..b, (1 : ℝ) / x = Real.log b - Real.log a := by
    intro a b ha hb
    have h := integral_inv_of_pos ha hb
    rw [Real.log_div (ne_of_gt hb) (ne_of_gt ha)] at h
    simpa [one_div] using h
  have h_step_pos : ∀ n : ℕ, 1 ≤ n → d (n + 1) < d n := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have h_diff : d n - d (n + 1) =
        (∫ x in (n : ℝ)..((n : ℝ) + 1), (1 : ℝ) / x) - 1 / ((n : ℝ) + 1) := by
      simp only [d, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
      rw [h_log_int n (n + 1) hn_pos hn1_pos]
      ring
    have h_int_gt : 1 / ((n : ℝ) + 1) < ∫ x in (n : ℝ)..((n : ℝ) + 1), (1 : ℝ) / x := by
      have h_const_eq : ∫ _ in (n : ℝ)..((n : ℝ) + 1), (1 : ℝ) / ((n : ℝ) + 1) =
          1 / ((n : ℝ) + 1) := by
        simp [intervalIntegral.integral_const]
      rw [← h_const_eq]
      apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by linarith)
      · exact continuousOn_const
      · exact continuousOn_const.div continuousOn_id
          (fun x hx => ne_of_gt (lt_of_lt_of_le hn_pos hx.1))
      · intro x hx
        exact one_div_le_one_div_of_le (lt_of_lt_of_le hn_pos (le_of_lt hx.1)) hx.2
      · refine ⟨(n : ℝ) + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
        exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
    linarith
  have h_pos : ∀ n : ℕ, 1 ≤ n → 0 < d n := by
    intro n hn
    have h_log_le : Real.log n < ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) := by
      have h_sum_int :
          ∑ k ∈ Finset.range (n - 1), ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (1 : ℝ) / x =
            Real.log n := by
        have h := sum_unit_integrals_eq (fun x => (1 : ℝ) / x)
          (continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt (lt_of_lt_of_le one_pos hx)))
          (n - 1)
        have h_n : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hn
        rw [h_n, h_log_int 1 n one_pos (by exact_mod_cast hn), Real.log_one, sub_zero] at h
        exact h
      have h_le_sum :
          ∑ k ∈ Finset.range (n - 1), ∫ x in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (1 : ℝ) / x ≤
            ∑ k ∈ Finset.range (n - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro k _
        have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have h_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + 1)
        have h_const : ∫ _ in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (1 : ℝ) / ((k + 1 : ℕ) : ℝ) =
            (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
          simp [intervalIntegral.integral_const]; ring
        rw [← h_const]
        apply intervalIntegral.integral_mono_on h_le
        · refine (continuousOn_const.div continuousOn_id ?_).intervalIntegrable
          rw [Set.uIcc_of_le h_le]
          intro x hx
          exact ne_of_gt (lt_of_lt_of_le hk_pos hx.1)
        · exact intervalIntegrable_const
        · intro x hx
          exact one_div_le_one_div_of_le hk_pos hx.1
      have h_split :
          ∑ k ∈ Finset.range n, (1 : ℝ) / (k + 1) =
            (∑ k ∈ Finset.range (n - 1), (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) + 1 / (n : ℝ) := by
        have h_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
        conv_lhs => rw [h_eq]
        rw [Finset.sum_range_succ]
        have h_n : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hn
        simp only [Nat.cast_add, Nat.cast_one, h_n]
      have h_inv_pos : (0 : ℝ) < 1 / (n : ℝ) := by
        exact one_div_pos.mpr (by exact_mod_cast hn)
      linarith
    simp only [d]
    linarith
  have h_d1 : d 1 = 1 := by
    simp [d, Real.log_one]
  have h_anti : Antitone (fun m : ℕ => d (m + 1)) := by
    apply antitone_nat_of_succ_le
    intro m
    exact le_of_lt (h_step_pos (m + 1) (Nat.succ_pos m))
  have h_bdd : BddBelow (Set.range (fun m : ℕ => d (m + 1))) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact le_of_lt (h_pos (m + 1) (Nat.succ_pos m))
  have h_tend : Tendsto (fun m : ℕ => d (m + 1)) atTop (𝓝 (⨅ m : ℕ, d (m + 1))) :=
    tendsto_atTop_ciInf h_anti h_bdd
  refine ⟨⨅ m : ℕ, d (m + 1), ?_, ?_, ?_⟩
  · exact le_ciInf (fun m => le_of_lt (h_pos (m + 1) (Nat.succ_pos m)))
  · exact le_trans (ciInf_le h_bdd 0) (by simpa using le_of_eq h_d1)
  · have h_shift : Tendsto (fun n : ℕ => d (n - 1 + 1)) atTop (𝓝 (⨅ m : ℕ, d (m + 1))) :=
      h_tend.comp (tendsto_sub_atTop_nat 1)
    apply h_shift.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [d, Nat.sub_add_cancel hn]

end Part2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `cauchy_maclaurin_integral_test` are jointly
satisfiable by the non-constant, positive function `f(x) = 1 / x²` on `[1, ∞)`.
-/
lemma cauchy_maclaurin_integral_test_witness :
    ∃ f : ℝ → ℝ,
      ContinuousOn f (Set.Ici 1) ∧
      AntitoneOn f (Set.Ici 1) ∧
      (∀ x ∈ Set.Ici (1 : ℝ), 0 ≤ f x) ∧
      (Set.Ici (1 : ℝ)).Nonempty ∧
      (∃ x₁ ∈ Set.Ici (1 : ℝ), ∃ x₂ ∈ Set.Ici (1 : ℝ), f x₁ ≠ f x₂) := by
  refine ⟨fun x => 1 / x ^ 2, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le one_pos hx)))
  · intro x hx y hy hxy
    have hx_pos : (0 : ℝ) < x := lt_of_lt_of_le one_pos hx
    exact one_div_le_one_div_of_le (pow_pos hx_pos 2) (pow_le_pow_left₀ (le_of_lt hx_pos) hxy 2)
  · intro x hx
    exact div_nonneg zero_le_one (sq_nonneg x)
  · exact ⟨1, Set.mem_Ici.mpr le_rfl⟩
  · refine ⟨1, Set.mem_Ici.mpr le_rfl, 2, by norm_num, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.partial_sum_integral_sandwich' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partial_sum_integral_sandwich

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.cauchy_maclaurin_integral_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_maclaurin_integral_test

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.cauchy_maclaurin_remainder_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_maclaurin_remainder_bounds

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.euler_mascheroni_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euler_mascheroni_exists

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.cauchy_maclaurin_integral_test_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_maclaurin_integral_test_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
