-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Countable
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 4 — Countability and Cardinality of Sets
# Target: Theorem: Uncountability of the Real Numbers and Equipotence of `(0, 1)`, `[0, 1]`, and `ℝ`
# Markdown Proof: [[Proof of the Uncountability of the Real Numbers]]
# Primary Source: Zorich, *Mathematical Analysis I*, 2nd ed., 2015, Ch. 2, §2.2, Thm. 1
  (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas

/--
Computes the `n`-th partial sum of the base-10 decimal expansion with digit sequence `d`.
-/
private noncomputable def decimalPartialSum (d : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, (d k : ℝ) / (10 : ℝ) ^ (k + 1)

/--
States that a digit sequence contains only decimal digits and does not terminate in an
infinite tail of nines.
-/
private def IsCanonicalDecimal (d : ℕ → ℕ) : Prop :=
  (∀ k : ℕ, d k < 10) ∧ (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ d k ≠ 9)

/--
Verifies that the geometric series `∑_{k=0}^{n-1} 9 / 10^{k+1}` equals `1 - 1 / 10^n`.
-/
private lemma decimal_nine_partial_sum (n : ℕ) :
    decimalPartialSum (fun _ => 9) n = 1 - 1 / (10 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [decimalPartialSum]
  | succ n ih =>
    unfold decimalPartialSum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    have h_pow_pos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    have h_pow_ne : (10 : ℝ) ^ n ≠ 0 := ne_of_gt h_pow_pos
    field_simp [h_pow_ne]
    ring

/--
Verifies that each partial sum of a valid decimal sequence is non-negative and monotone.
-/
private lemma decimalPartialSum_mono {d : ℕ → ℕ} :
    Monotone (decimalPartialSum d) := by
  intro m n hmn
  unfold decimalPartialSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
  intro k _ _
  positivity

/--
Bounds the difference between any two partial sums of a decimal digit sequence by the
corresponding power of `10⁻¹`.
-/
private lemma decimalPartialSum_tail_le {d : ℕ → ℕ} (h_digit : ∀ k : ℕ, d k < 10) (m n : ℕ)
    (hmn : m ≤ n) :
    decimalPartialSum d n - decimalPartialSum d m ≤
      1 / (10 : ℝ) ^ m - 1 / (10 : ℝ) ^ n := by
  have h_diff_eq :
      decimalPartialSum d n - decimalPartialSum d m =
        ∑ k ∈ Finset.Ico m n, (d k : ℝ) / (10 : ℝ) ^ (k + 1) := by
    unfold decimalPartialSum
    have := Finset.sum_range_add_sum_Ico (fun k => (d k : ℝ) / (10 : ℝ) ^ (k + 1)) hmn
    linarith
  have h_nine_eq :
      decimalPartialSum (fun _ => 9) n - decimalPartialSum (fun _ => 9) m =
        ∑ k ∈ Finset.Ico m n, (9 : ℝ) / (10 : ℝ) ^ (k + 1) := by
    unfold decimalPartialSum
    have := Finset.sum_range_add_sum_Ico (fun k => (9 : ℝ) / (10 : ℝ) ^ (k + 1)) hmn
    linarith
  calc
    decimalPartialSum d n - decimalPartialSum d m
        = ∑ k ∈ Finset.Ico m n, (d k : ℝ) / (10 : ℝ) ^ (k + 1) := h_diff_eq
    _ ≤ ∑ k ∈ Finset.Ico m n, (9 : ℝ) / (10 : ℝ) ^ (k + 1) := by
        apply Finset.sum_le_sum
        intro k _
        have h_dk : (d k : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ (h_digit k)
        have h_pos : (0 : ℝ) < (10 : ℝ) ^ (k + 1) := by positivity
        exact div_le_div_of_nonneg_right h_dk (le_of_lt h_pos)
    _ = decimalPartialSum (fun _ => 9) n - decimalPartialSum (fun _ => 9) m := h_nine_eq.symm
    _ = (1 - 1 / (10 : ℝ) ^ n) - (1 - 1 / (10 : ℝ) ^ m) := by
        rw [decimal_nine_partial_sum n, decimal_nine_partial_sum m]
    _ = 1 / (10 : ℝ) ^ m - 1 / (10 : ℝ) ^ n := by ring

/--
Refines the tail bound strictly whenever some digit strictly inside `[m, n)` is less than `9`.
-/
private lemma decimalPartialSum_tail_lt {d : ℕ → ℕ} (h_digit : ∀ k : ℕ, d k < 10)
    (m n j : ℕ) (hmj : m ≤ j) (hjn : j < n) (h_ne : d j ≠ 9) :
    decimalPartialSum d n - decimalPartialSum d m ≤
      1 / (10 : ℝ) ^ m - 1 / (10 : ℝ) ^ n - 1 / (10 : ℝ) ^ (j + 1) := by
  have hmn : m ≤ n := le_of_lt (lt_of_le_of_lt hmj hjn)
  have h_diff_eq :
      decimalPartialSum d n - decimalPartialSum d m =
        ∑ k ∈ Finset.Ico m n, (d k : ℝ) / (10 : ℝ) ^ (k + 1) := by
    unfold decimalPartialSum
    have := Finset.sum_range_add_sum_Ico (fun k => (d k : ℝ) / (10 : ℝ) ^ (k + 1)) hmn
    linarith
  have h_nine_eq :
      decimalPartialSum (fun _ => 9) n - decimalPartialSum (fun _ => 9) m =
        ∑ k ∈ Finset.Ico m n, (9 : ℝ) / (10 : ℝ) ^ (k + 1) := by
    unfold decimalPartialSum
    have := Finset.sum_range_add_sum_Ico (fun k => (9 : ℝ) / (10 : ℝ) ^ (k + 1)) hmn
    linarith
  have h_bound :
      (∑ k ∈ Finset.Ico m n, ((9 : ℝ) - (d k : ℝ)) / (10 : ℝ) ^ (k + 1)) ≥
        1 / (10 : ℝ) ^ (j + 1) := by
    have hj_mem : j ∈ Finset.Ico m n := Finset.mem_Ico.mpr ⟨hmj, hjn⟩
    have h_single :
        (1 : ℝ) / (10 : ℝ) ^ (j + 1) ≤ ((9 : ℝ) - (d j : ℝ)) / (10 : ℝ) ^ (j + 1) := by
      have h_dj_le : d j ≤ 8 := by
        have := h_digit j
        omega
      have h_cast : (1 : ℝ) ≤ (9 : ℝ) - (d j : ℝ) := by
        have : (d j : ℝ) ≤ 8 := by exact_mod_cast h_dj_le
        linarith
      exact div_le_div_of_nonneg_right h_cast (by positivity)
    calc
      (1 : ℝ) / (10 : ℝ) ^ (j + 1)
          ≤ ((9 : ℝ) - (d j : ℝ)) / (10 : ℝ) ^ (j + 1) := h_single
      _ ≤ ∑ k ∈ Finset.Ico m n, ((9 : ℝ) - (d k : ℝ)) / (10 : ℝ) ^ (k + 1) := by
          apply Finset.single_le_sum _ hj_mem
          intro k _
          have h_dk : (d k : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ (h_digit k)
          exact div_nonneg (by linarith) (by positivity)
  have h_sub :
      (∑ k ∈ Finset.Ico m n, ((9 : ℝ) - (d k : ℝ)) / (10 : ℝ) ^ (k + 1)) =
        (∑ k ∈ Finset.Ico m n, (9 : ℝ) / (10 : ℝ) ^ (k + 1)) -
          (∑ k ∈ Finset.Ico m n, (d k : ℝ) / (10 : ℝ) ^ (k + 1)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [h_diff_eq]
  rw [h_sub] at h_bound
  have h_nine_val :
      ∑ k ∈ Finset.Ico m n, (9 : ℝ) / (10 : ℝ) ^ (k + 1) =
        1 / (10 : ℝ) ^ m - 1 / (10 : ℝ) ^ n := by
    rw [← h_nine_eq, decimal_nine_partial_sum n, decimal_nine_partial_sum m]
    ring
  linarith

/--
Certifies that the partial sums of any decimal digit sequence are bounded above by `1`.
-/
private lemma decimalPartialSum_bddAbove {d : ℕ → ℕ} (h_digit : ∀ k : ℕ, d k < 10) :
    BddAbove (Set.range (decimalPartialSum d)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  have h_tail := decimalPartialSum_tail_le h_digit 0 n (Nat.zero_le n)
  have h_zero : decimalPartialSum d 0 = 0 := by simp [decimalPartialSum]
  have h_pow_pos : (0 : ℝ) < 1 / (10 : ℝ) ^ n := by positivity
  simp only [pow_zero, div_one, h_zero, sub_zero] at h_tail
  linarith

/--
Constructs the greedy canonical decimal digit sequence for a real number `x`.
-/
private noncomputable def greedyDecimalDigit (x : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (x * (10 : ℝ) ^ (k + 1)) % 10

/--
Identifies the `n`-th partial sum of `greedyDecimalDigit x` with the truncated integer
approximation `⌊x · 10^n⌋ / 10^n`.
-/
private lemma decimalPartialSum_greedy (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (n : ℕ) :
    decimalPartialSum (greedyDecimalDigit x) n =
      (Nat.floor (x * (10 : ℝ) ^ n) : ℝ) / (10 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [decimalPartialSum, Nat.floor_eq_zero.mpr hx1]
  | succ n ih =>
    unfold decimalPartialSum at ih ⊢
    rw [Finset.sum_range_succ, ih]
    set q := Nat.floor (x * (10 : ℝ) ^ n)
    set r := Nat.floor (x * (10 : ℝ) ^ (n + 1))
    have h_low : (10 * q : ℕ) ≤ r := by
      apply Nat.le_floor
      push_cast
      have h_q : (q : ℝ) ≤ x * (10 : ℝ) ^ n := Nat.floor_le (by positivity)
      calc
        10 * (q : ℝ) ≤ 10 * (x * (10 : ℝ) ^ n) := by linarith
        _ = x * (10 : ℝ) ^ (n + 1) := by ring
    have h_high : r < 10 * (q + 1) := by
      apply (Nat.floor_lt (by positivity)).mpr
      push_cast
      have h_q : x * (10 : ℝ) ^ n < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      calc
        x * (10 : ℝ) ^ (n + 1) = 10 * (x * (10 : ℝ) ^ n) := by ring
        _ < 10 * ((q : ℝ) + 1) := by linarith
    have h_eq_nat : 10 * q + r % 10 = r := by omega
    have h_eq_real : (10 : ℝ) * (q : ℝ) + ((r % 10 : ℕ) : ℝ) = (r : ℝ) := by
      exact_mod_cast h_eq_nat
    have h_pow_ne : (10 : ℝ) ^ n ≠ 0 := by positivity
    unfold greedyDecimalDigit
    change (q : ℝ) / (10 : ℝ) ^ n + ((r % 10 : ℕ) : ℝ) / (10 : ℝ) ^ (n + 1) =
      (r : ℝ) / (10 : ℝ) ^ (n + 1)
    field_simp [h_pow_ne]
    rw [← h_eq_real]
    ring

/--
Certifies that every `x ∈ (0, 1)` admits a canonical decimal expansion converging to `x`.
-/
private lemma exists_canonical_decimal (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ d : ℕ → ℕ, IsCanonicalDecimal d ∧ ⨆ n : ℕ, decimalPartialSum d n = x := by
  refine ⟨greedyDecimalDigit x, ?_, ?_⟩
  · refine ⟨fun k => Nat.mod_lt _ (by norm_num), ?_⟩
    intro N
    by_contra h_all_nine
    push Not at h_all_nine
    have h_gap_pos :
        0 < decimalPartialSum (greedyDecimalDigit x) N + 1 / (10 : ℝ) ^ N - x := by
      rw [decimalPartialSum_greedy x (le_of_lt hx.1) hx.2 N]
      have h_lt : x * (10 : ℝ) ^ N < (Nat.floor (x * (10 : ℝ) ^ N) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h_pow_pos : (0 : ℝ) < (10 : ℝ) ^ N := by positivity
      have h_div_lt : x < ((Nat.floor (x * (10 : ℝ) ^ N) : ℝ) + 1) / (10 : ℝ) ^ N :=
        (lt_div_iff₀ h_pow_pos).mpr h_lt
      rw [add_div] at h_div_lt
      linarith
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one h_gap_pos (by norm_num : (1 / 10 : ℝ) < 1)
    have h_eq_all :
        ∀ m' : ℕ,
          decimalPartialSum (greedyDecimalDigit x) (N + m') -
            decimalPartialSum (greedyDecimalDigit x) N =
            1 / (10 : ℝ) ^ N - 1 / (10 : ℝ) ^ (N + m') := by
      intro m'
      induction m' with
      | zero => simp
      | succ m' ihm =>
        have h_step :
            decimalPartialSum (greedyDecimalDigit x) (N + (m' + 1)) =
              decimalPartialSum (greedyDecimalDigit x) (N + m') +
                (9 : ℝ) / (10 : ℝ) ^ (N + m' + 1) := by
          unfold decimalPartialSum
          rw [show N + (m' + 1) = (N + m') + 1 by omega, Finset.sum_range_succ,
            h_all_nine (N + m') (by omega)]
          norm_num
        have h_sub_eq :
            decimalPartialSum (greedyDecimalDigit x) (N + (m' + 1)) -
              decimalPartialSum (greedyDecimalDigit x) N =
              (decimalPartialSum (greedyDecimalDigit x) (N + m') -
                decimalPartialSum (greedyDecimalDigit x) N) +
                (9 : ℝ) / (10 : ℝ) ^ (N + m' + 1) := by linarith
        rw [h_sub_eq, ihm]
        have h_pow_ne : (10 : ℝ) ^ (N + m') ≠ 0 := by positivity
        rw [show N + (m' + 1) = N + m' + 1 by omega]
        field_simp [h_pow_ne]
        ring
    have h_eq := h_eq_all m
    have h_le_x : decimalPartialSum (greedyDecimalDigit x) (N + m) ≤ x := by
      rw [decimalPartialSum_greedy x (le_of_lt hx.1) hx.2 (N + m)]
      have h_pow_pos : (0 : ℝ) < (10 : ℝ) ^ (N + m) := by positivity
      exact (div_le_iff₀ h_pow_pos).mpr (Nat.floor_le (mul_nonneg (le_of_lt hx.1) (le_of_lt h_pow_pos)))
    have h_pow_le : (1 / (10 : ℝ) ^ (N + m)) ≤ (1 / 10 : ℝ) ^ m := by
      rw [one_div_pow]
      refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
      exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (Nat.le_add_left m N)
    linarith
  · apply le_antisymm
    · apply ciSup_le
      intro n
      rw [decimalPartialSum_greedy x (le_of_lt hx.1) hx.2 n]
      have h_pow_pos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
      exact (div_le_iff₀ h_pow_pos).mpr (Nat.floor_le (mul_nonneg (le_of_lt hx.1) (le_of_lt h_pow_pos)))
    · by_contra h_lt
      push Not at h_lt
      have h_gap_pos : 0 < x - ⨆ n : ℕ, decimalPartialSum (greedyDecimalDigit x) n :=
        sub_pos.mpr h_lt
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h_gap_pos (by norm_num : (1 / 10 : ℝ) < 1)
      have h_bdd : BddAbove (Set.range (decimalPartialSum (greedyDecimalDigit x))) :=
        decimalPartialSum_bddAbove (fun k => Nat.mod_lt _ (by norm_num))
      have h_le_sup :
          decimalPartialSum (greedyDecimalDigit x) n ≤
            ⨆ k : ℕ, decimalPartialSum (greedyDecimalDigit x) k :=
        le_ciSup h_bdd n
      have h_upper : x < decimalPartialSum (greedyDecimalDigit x) n + 1 / (10 : ℝ) ^ n := by
        rw [decimalPartialSum_greedy x (le_of_lt hx.1) hx.2 n]
        have h_pow_pos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
        have h_fl : x * (10 : ℝ) ^ n < (Nat.floor (x * (10 : ℝ) ^ n) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h_div := (lt_div_iff₀ h_pow_pos).mpr h_fl
        rw [add_div] at h_div
        exact h_div
      rw [one_div_pow] at hn
      linarith

/--
Proves that if two canonical decimal expansions satisfy `a m < b m` at their first index of
disagreement `m`, then the supremum of `a`'s partial sums is strictly less than that of `b`.
-/
private lemma canonical_decimal_lt_of_first_diff {a b : ℕ → ℕ}
    (ha : IsCanonicalDecimal a) (hb : IsCanonicalDecimal b)
    (m : ℕ) (h_eq : ∀ k < m, a k = b k) (h_lt : a m < b m) :
    (⨆ n : ℕ, decimalPartialSum a n) < ⨆ n : ℕ, decimalPartialSum b n := by
  have h_pref_eq : decimalPartialSum a m = decimalPartialSum b m := by
    unfold decimalPartialSum
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [h_eq k (Finset.mem_range.mp hk)]
  obtain ⟨j, hmj, h_aj_ne⟩ := ha.2 (m + 1)
  have h_a_bound :
      (⨆ n : ℕ, decimalPartialSum a n) ≤
        decimalPartialSum a (m + 1) + 1 / (10 : ℝ) ^ (m + 1) - 1 / (10 : ℝ) ^ (j + 1) := by
    apply ciSup_le
    intro n
    by_cases h_le : n ≤ j + 1
    · have h_mono : decimalPartialSum a n ≤ decimalPartialSum a (j + 1) :=
        decimalPartialSum_mono h_le
      have h_tail := decimalPartialSum_tail_lt ha.1 (m + 1) (j + 1) j hmj (Nat.lt_succ_self j)
        h_aj_ne
      have h_pow_pos : (0 : ℝ) < 1 / (10 : ℝ) ^ (j + 1) := by positivity
      linarith
    · push Not at h_le
      have h_tail := decimalPartialSum_tail_lt ha.1 (m + 1) n j hmj (by omega) h_aj_ne
      have h_pow_pos : (0 : ℝ) < 1 / (10 : ℝ) ^ n := by positivity
      linarith
  have h_step_le :
      decimalPartialSum a (m + 1) + 1 / (10 : ℝ) ^ (m + 1) ≤ decimalPartialSum b (m + 1) := by
    unfold decimalPartialSum
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have h_pref :
        ∑ k ∈ Finset.range m, (a k : ℝ) / (10 : ℝ) ^ (k + 1) =
          ∑ k ∈ Finset.range m, (b k : ℝ) / (10 : ℝ) ^ (k + 1) :=
      h_pref_eq
    have h_digit_le : (a m : ℝ) + 1 ≤ (b m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h_lt
    have h_pow_pos : (0 : ℝ) < (10 : ℝ) ^ (m + 1) := by positivity
    have h_div_le : ((a m : ℝ) + 1) / (10 : ℝ) ^ (m + 1) ≤ (b m : ℝ) / (10 : ℝ) ^ (m + 1) :=
      div_le_div_of_nonneg_right h_digit_le (le_of_lt h_pow_pos)
    rw [add_div] at h_div_le
    linarith
  have h_b_ge : decimalPartialSum b (m + 1) ≤ ⨆ n : ℕ, decimalPartialSum b n :=
    le_ciSup (decimalPartialSum_bddAbove hb.1) (m + 1)
  have h_gap_pos : (0 : ℝ) < 1 / (10 : ℝ) ^ (j + 1) := by positivity
  linarith

/--
Proves uniqueness of canonical decimal expansions: equal suprema imply identical digits at
every position.
-/
private lemma canonical_decimal_unique {a b : ℕ → ℕ}
    (ha : IsCanonicalDecimal a) (hb : IsCanonicalDecimal b)
    (h_eq : (⨆ n : ℕ, decimalPartialSum a n) = ⨆ n : ℕ, decimalPartialSum b n) :
    ∀ k : ℕ, a k = b k := by
  by_contra h_ne
  classical
  push Not at h_ne
  let m := Nat.find h_ne
  have hm_ne : a m ≠ b m := Nat.find_spec h_ne
  have hm_min : ∀ k < m, a k = b k := fun k hk => by
    by_contra h
    exact Nat.find_min h_ne hk h
  rcases lt_or_gt_of_ne hm_ne with h_lt | h_gt
  · exact ne_of_lt (canonical_decimal_lt_of_first_diff ha hb m hm_min h_lt) h_eq
  · have hm_min' : ∀ k < m, b k = a k := fun k hk => (hm_min k hk).symm
    exact ne_of_lt (canonical_decimal_lt_of_first_diff hb ha m hm_min' h_gt) h_eq.symm

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes that the open unit interval `(0, 1) ⊂ ℝ` is uncountable by Cantor's diagonal
argument applied to canonical base-10 decimal expansions.
-/
theorem uncountable_unit_open_interval : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
  intro h_count
  -- Milestone 1: Since `(0, 1)` contains `{1 / (n + 2) | n ∈ ℕ}`, it is non-empty and countable,
  -- yielding a surjective enumeration `x : ℕ → (0, 1)`.
  have h_nonempty : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨x, hx_surj⟩ := h_count.exists_eq_range h_nonempty
  have h_mem : ∀ n : ℕ, x n ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n
    rw [hx_surj]
    exact ⟨n, rfl⟩
  -- Milestone 2: Assign each enumerated term `x n` its unique canonical decimal expansion.
  classical
  choose d hd_canon hd_sup using fun n => exists_canonical_decimal (x n) (h_mem n)
  -- Milestone 3: Define the diagonal digit sequence `y_k ∈ {1, 2}` differing from `d k k`.
  let yDigit : ℕ → ℕ := fun k => if d k k ≠ 1 then 1 else 2
  have hy_diag_ne : ∀ k : ℕ, yDigit k ≠ d k k := by
    intro k
    dsimp [yDigit]
    split_ifs with h
    · omega
    · exact Ne.symm h
  have hy_canon : IsCanonicalDecimal yDigit := by
    refine ⟨?_, ?_⟩
    · intro k
      dsimp [yDigit]
      split_ifs <;> norm_num
    · intro N
      refine ⟨N, le_rfl, ?_⟩
      dsimp [yDigit]
      split_ifs <;> norm_num
  -- Milestone 4: Construct `y := ⨆ n, ∑_{k=0}^{n-1} yDigit k / 10^{k+1}` and prove `1/10 ≤ y ≤ 2/9`.
  let y : ℝ := ⨆ n : ℕ, decimalPartialSum yDigit n
  have hy_ge : (1 : ℝ) / 10 ≤ y := by
    have h_first : (1 : ℝ) / 10 ≤ decimalPartialSum yDigit 1 := by
      unfold decimalPartialSum
      rw [Finset.sum_range_one, pow_one]
      have h_d0 : (1 : ℝ) ≤ (yDigit 0 : ℝ) := by
        dsimp [yDigit]
        split_ifs <;> norm_num
      exact div_le_div_of_nonneg_right h_d0 (by norm_num)
    exact le_trans h_first (le_ciSup (decimalPartialSum_bddAbove hy_canon.1) 1)
  have hy_le : y ≤ 2 / 9 := by
    apply ciSup_le
    intro n
    have h_le_two :
        decimalPartialSum yDigit n ≤ decimalPartialSum (fun _ => 2) n := by
      unfold decimalPartialSum
      apply Finset.sum_le_sum
      intro k _
      have h_dk : (yDigit k : ℝ) ≤ 2 := by
        dsimp [yDigit]
        split_ifs <;> norm_num
      exact div_le_div_of_nonneg_right h_dk (by positivity)
    have h_two_eq :
        decimalPartialSum (fun _ => 2) n = (2 / 9 : ℝ) * (1 - 1 / (10 : ℝ) ^ n) := by
      rw [← decimal_nine_partial_sum n]
      unfold decimalPartialSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have h_pow_pos : (0 : ℝ) < 1 / (10 : ℝ) ^ n := by positivity
    linarith
  have hy_mem : y ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- Milestone 5: Because `x` enumerates `(0, 1)`, some index `k` satisfies `x k = y`,
  -- contradicting `yDigit k ≠ d k k` via uniqueness of canonical decimal expansions.
  rw [hx_surj] at hy_mem
  obtain ⟨k, hk⟩ := hy_mem
  have h_sup_eq :
      (⨆ n : ℕ, decimalPartialSum yDigit n) = ⨆ n : ℕ, decimalPartialSum (d k) n := by
    change y = ⨆ n : ℕ, decimalPartialSum (d k) n
    rw [← hk, hd_sup k]
  have h_digit_eq := canonical_decimal_unique hy_canon (hd_canon k) h_sup_eq k
  exact hy_diag_ne k h_digit_eq

/--
Establishes that the closed unit interval `[0, 1] ⊂ ℝ` is uncountable.
-/
theorem uncountable_unit_closed_interval : ¬ (Set.Icc (0 : ℝ) 1).Countable := by
  intro h_count
  have h_sub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self
  exact uncountable_unit_open_interval (h_count.mono h_sub)

/--
Establishes that the set of real numbers `ℝ` is uncountable.
-/
theorem uncountable_real_numbers : ¬ (Set.univ : Set ℝ).Countable := by
  intro h_count
  exact uncountable_unit_open_interval (h_count.mono (Set.subset_univ _))

/--
Explicit bijection between the closed unit interval `[0, 1]` and the open unit interval `(0, 1)`
constructed by shifting `{0, 1, 1/2, 1/3, ...}` onto `{1/2, 1/3, 1/4, ...}` and fixing all
other points.
-/
noncomputable def closedUnitIntervalEquivOpenUnitInterval :
    Set.Icc (0 : ℝ) 1 ≃ Set.Ioo (0 : ℝ) 1 := by
  classical
  let shiftFwd : ℝ → ℝ := fun x =>
    if x = 0 then 1 / 2
    else if x = 1 then 1 / 3
    else if h : ∃ n : ℕ, 2 ≤ n ∧ x = 1 / (n : ℝ) then
      1 / ((Nat.find h : ℝ) + 2)
    else x
  let shiftInv : ℝ → ℝ := fun y =>
    if y = 1 / 2 then 0
    else if y = 1 / 3 then 1
    else if h : ∃ n : ℕ, 2 ≤ n ∧ y = 1 / ((n : ℝ) + 2) then
      1 / (Nat.find h : ℝ)
    else y
  have h_inv_uniq : ∀ {n m : ℕ}, 2 ≤ n → 2 ≤ m →
      (1 : ℝ) / (n : ℝ) = 1 / (m : ℝ) → n = m := by
    intro n m hn hm h
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have h_eq : (n : ℝ) = (m : ℝ) := by
      have := (div_eq_div_iff (ne_of_gt hn_pos) (ne_of_gt hm_pos)).mp h
      linarith
    exact_mod_cast h_eq
  have h_inv_uniq2 : ∀ {n m : ℕ}, 2 ≤ n → 2 ≤ m →
      (1 : ℝ) / ((n : ℝ) + 2) = 1 / ((m : ℝ) + 2) → n = m := by
    intro n m hn hm h
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have h_eq : (n : ℝ) + 2 = (m : ℝ) + 2 := by
      have := (div_eq_div_iff (ne_of_gt hn_pos) (ne_of_gt hm_pos)).mp h
      linarith
    have h_nm : (n : ℝ) = (m : ℝ) := by linarith
    exact_mod_cast h_nm
  have h_fwd_mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, shiftFwd x ∈ Set.Ioo (0 : ℝ) 1 := by
    intro x hx
    dsimp [shiftFwd]
    split_ifs with h0 h1 hex
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩
    · have hspec := Nat.find_spec hex
      have hn : (2 : ℝ) ≤ (Nat.find hex : ℝ) := by exact_mod_cast hspec.1
      refine ⟨by positivity, ?_⟩
      exact (div_lt_one (by linarith)).mpr (by linarith)
    · exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
  have h_inv_mem : ∀ y ∈ Set.Ioo (0 : ℝ) 1, shiftInv y ∈ Set.Icc (0 : ℝ) 1 := by
    intro y hy
    dsimp [shiftInv]
    split_ifs with h2 h3 hex
    · exact ⟨le_rfl, by norm_num⟩
    · exact ⟨by norm_num, le_rfl⟩
    · have hspec := Nat.find_spec hex
      have hn : (2 : ℝ) ≤ (Nat.find hex : ℝ) := by exact_mod_cast hspec.1
      refine ⟨by positivity, ?_⟩
      exact (div_le_one (by linarith)).mpr (by linarith)
    · exact ⟨le_of_lt hy.1, le_of_lt hy.2⟩
  refine
    { toFun := fun x => ⟨shiftFwd x.val, h_fwd_mem x.val x.property⟩
      invFun := fun y => ⟨shiftInv y.val, h_inv_mem y.val y.property⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro ⟨x, hx⟩
    apply Subtype.ext
    change shiftInv (shiftFwd x) = x
    by_cases h0 : x = 0
    · have hf : shiftFwd x = 1 / 2 := by dsimp [shiftFwd]; simp [h0]
      rw [hf]; dsimp [shiftInv]; simp [h0]
    · by_cases h1 : x = 1
      · have hf : shiftFwd x = 1 / 3 := by dsimp [shiftFwd]; simp [h1]
        rw [hf]; dsimp [shiftInv]; norm_num [h1]
      · by_cases hex : ∃ n : ℕ, 2 ≤ n ∧ x = 1 / (n : ℝ)
        · set n := Nat.find hex
          have hspec : 2 ≤ n ∧ x = 1 / (n : ℝ) := Nat.find_spec hex
          have hf : shiftFwd x = 1 / ((n : ℝ) + 2) := by
            dsimp [shiftFwd]
            rw [ite_eq_right h0, ite_eq_right h1, dite_eq_left hex]
          rw [hf]
          have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hspec.1
          have h_ne_half : (1 : ℝ) / ((n : ℝ) + 2) ≠ 1 / 2 := by
            intro heq
            have := (div_eq_div_iff (by positivity : (n : ℝ) + 2 ≠ 0) (by norm_num)).mp heq
            linarith
          have h_ne_third : (1 : ℝ) / ((n : ℝ) + 2) ≠ 1 / 3 := by
            intro heq
            have := (div_eq_div_iff (by positivity : (n : ℝ) + 2 ≠ 0) (by norm_num)).mp heq
            linarith
          have h_ex_inv : ∃ m : ℕ, 2 ≤ m ∧ (1 : ℝ) / ((n : ℝ) + 2) = 1 / ((m : ℝ) + 2) :=
            ⟨n, hspec.1, rfl⟩
          dsimp [shiftInv]
          rw [ite_eq_right h_ne_half, ite_eq_right h_ne_third, dite_eq_left h_ex_inv]
          have hm_spec := Nat.find_spec h_ex_inv
          have h_eq_nm : Nat.find h_ex_inv = n := h_inv_uniq2 hm_spec.1 hspec.1 hm_spec.2.symm
          rw [h_eq_nm, ← hspec.2]
        · have hf : shiftFwd x = x := by
            dsimp [shiftFwd]
            rw [ite_eq_right h0, ite_eq_right h1, dite_eq_right hex]
          rw [hf]
          have h_ne_half : x ≠ 1 / 2 := by
            intro hx2
            exact hex ⟨2, le_rfl, by simpa using hx2⟩
          have h_ne_third : x ≠ 1 / 3 := by
            intro hx3
            exact hex ⟨3, by norm_num, by simpa using hx3⟩
          have h_not_ex : ¬ ∃ m : ℕ, 2 ≤ m ∧ x = 1 / ((m : ℝ) + 2) := by
            rintro ⟨m, hm, hxm⟩
            refine hex ⟨m + 2, by omega, ?_⟩
            push_cast
            exact hxm
          dsimp [shiftInv]
          rw [ite_eq_right h_ne_half, ite_eq_right h_ne_third, dite_eq_right h_not_ex]
  · intro ⟨y, hy⟩
    apply Subtype.ext
    change shiftFwd (shiftInv y) = y
    by_cases h2 : y = 1 / 2
    · have hi : shiftInv y = 0 := by dsimp [shiftInv]; simp [h2]
      rw [hi]; dsimp [shiftFwd]; simp [h2]
    · by_cases h3 : y = 1 / 3
      · have hi : shiftInv y = 1 := by dsimp [shiftInv]; norm_num [h3]
        rw [hi]; dsimp [shiftFwd]; norm_num [h3]
      · by_cases hex : ∃ n : ℕ, 2 ≤ n ∧ y = 1 / ((n : ℝ) + 2)
        · set n := Nat.find hex
          have hspec : 2 ≤ n ∧ y = 1 / ((n : ℝ) + 2) := Nat.find_spec hex
          have hi : shiftInv y = 1 / (n : ℝ) := by
            dsimp [shiftInv]
            rw [ite_eq_right h2, ite_eq_right h3, dite_eq_left hex]
          rw [hi]
          have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hspec.1
          have h_ne_zero : (1 : ℝ) / (n : ℝ) ≠ 0 := by positivity
          have h_ne_one : (1 : ℝ) / (n : ℝ) ≠ 1 := by
            intro heq
            have := (div_eq_one_iff_eq (by linarith : (n : ℝ) ≠ 0)).mp heq
            linarith
          have h_ex_fwd : ∃ m : ℕ, 2 ≤ m ∧ (1 : ℝ) / (n : ℝ) = 1 / (m : ℝ) :=
            ⟨n, hspec.1, rfl⟩
          dsimp [shiftFwd]
          rw [ite_eq_right h_ne_zero, ite_eq_right h_ne_one, dite_eq_left h_ex_fwd]
          have hm_spec := Nat.find_spec h_ex_fwd
          have h_eq_nm : Nat.find h_ex_fwd = n := h_inv_uniq hm_spec.1 hspec.1 hm_spec.2.symm
          rw [h_eq_nm, ← hspec.2]
        · have hi : shiftInv y = y := by
            dsimp [shiftInv]
            rw [ite_eq_right h2, ite_eq_right h3, dite_eq_right hex]
          rw [hi]
          have h_ne_zero : y ≠ 0 := ne_of_gt hy.1
          have h_ne_one : y ≠ 1 := ne_of_lt hy.2
          have h_not_ex : ¬ ∃ m : ℕ, 2 ≤ m ∧ y = 1 / (m : ℝ) := by
            rintro ⟨m, hm, hym⟩
            by_cases hm2 : m = 2
            · subst hm2; exact h2 (by simpa using hym)
            · by_cases hm3 : m = 3
              · subst hm3; exact h3 (by simpa using hym)
              · refine hex ⟨m - 2, by omega, ?_⟩
                have hcast : ((m - 2 : ℕ) : ℝ) + 2 = (m : ℝ) := by
                  exact_mod_cast (show m - 2 + 2 = m by omega)
                rw [hcast]
                exact hym
          dsimp [shiftFwd]
          rw [ite_eq_right h_ne_zero, ite_eq_right h_ne_one, dite_eq_right h_not_ex]

/--
Explicit algebraic bijection between the open unit interval `(0, 1)` and `ℝ` given by
`h(x) = (2x - 1) / (1 - |2x - 1|)` and `h⁻¹(y) = (1 + y / (1 + |y|)) / 2`.
-/
noncomputable def openUnitIntervalEquivReal : Set.Ioo (0 : ℝ) 1 ≃ ℝ where
  toFun x := (2 * x.val - 1) / (1 - |2 * x.val - 1|)
  invFun y :=
    ⟨(1 + y / (1 + |y|)) / 2, by
      have h_den_pos : 0 < 1 + |y| := by positivity
      have h_abs_lt : |y| < 1 + |y| := by linarith
      have h_frac_lt : |y / (1 + |y|)| < 1 := by
        rw [abs_div, abs_of_pos h_den_pos]
        exact (div_lt_one h_den_pos).mpr h_abs_lt
      have h_bounds := abs_lt.mp h_frac_lt
      exact ⟨by linarith, by linarith⟩⟩
  left_inv := by
    intro ⟨x, hx⟩
    apply Subtype.ext
    set v : ℝ := 2 * x - 1
    have hv_abs : |v| < 1 := by
      rw [abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h_den_pos : 0 < 1 - |v| := sub_pos.mpr hv_abs
    have h_den_ne : 1 - |v| ≠ 0 := ne_of_gt h_den_pos
    have h_abs_h : |v / (1 - |v|)| = |v| / (1 - |v|) := by
      rw [abs_div, abs_of_pos h_den_pos]
    have h_one_plus : 1 + |v / (1 - |v|)| = 1 / (1 - |v|) := by
      rw [h_abs_h]
      field_simp [h_den_ne]
      ring
    have h_frac : (v / (1 - |v|)) / (1 + |v / (1 - |v|)|) = v := by
      rw [h_one_plus]
      field_simp [h_den_ne]
    change (1 + (v / (1 - |v|)) / (1 + |v / (1 - |v|)|)) / 2 = x
    rw [h_frac]
    dsimp [v]
    ring
  right_inv := by
    intro y
    set u : ℝ := y / (1 + |y|)
    have h_den_pos : 0 < 1 + |y| := by positivity
    have h_den_ne : 1 + |y| ≠ 0 := ne_of_gt h_den_pos
    have h_two_sub : 2 * ((1 + u) / 2) - 1 = u := by ring
    have h_abs_u : |u| = |y| / (1 + |y|) := by
      dsimp [u]
      rw [abs_div, abs_of_pos h_den_pos]
    have h_one_sub : 1 - |u| = 1 / (1 + |y|) := by
      rw [h_abs_u]
      field_simp [h_den_ne]
      ring
    change (2 * ((1 + u) / 2) - 1) / (1 - |2 * ((1 + u) / 2) - 1|) = y
    rw [h_two_sub, h_one_sub]
    dsimp [u]
    field_simp [h_den_ne]

/--
Establishes that `(0, 1)`, `[0, 1]`, and `ℝ` are mutually equipotent.
-/
theorem unit_intervals_equipotent_real :
    Nonempty (Set.Icc (0 : ℝ) 1 ≃ Set.Ioo (0 : ℝ) 1) ∧
    Nonempty (Set.Ioo (0 : ℝ) 1 ≃ ℝ) ∧
    Nonempty (Set.Icc (0 : ℝ) 1 ≃ ℝ) :=
  ⟨⟨closedUnitIntervalEquivOpenUnitInterval⟩,
   ⟨openUnitIntervalEquivReal⟩,
   ⟨closedUnitIntervalEquivOpenUnitInterval.trans openUnitIntervalEquivReal⟩⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
-- Authorized exemption: `uncountable_unit_open_interval`, `uncountable_unit_closed_interval`,
-- and `uncountable_real_numbers` are impossibility theorems (`H → False`) with no custom
-- `Prop` hypotheses; `closedUnitIntervalEquivOpenUnitInterval` and `openUnitIntervalEquivReal`
-- are explicit bijections between canonical domains. The witness below certifies non-emptiness
-- and non-degeneracy of the underlying intervals.

/--
Certifies that the open unit interval `(0, 1)` is non-empty and contains two distinct points.
-/
lemma unit_open_interval_nondegenerate_witness :
    ∃ x₁ ∈ Set.Ioo (0 : ℝ) 1, ∃ x₂ ∈ Set.Ioo (0 : ℝ) 1, x₁ ≠ x₂ := by
  refine ⟨1 / 3, ⟨by norm_num, by norm_num⟩, 2 / 3, ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.uncountable_unit_open_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uncountable_unit_open_interval

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.uncountable_unit_closed_interval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uncountable_unit_closed_interval

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.uncountable_real_numbers' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uncountable_real_numbers

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.closedUnitIntervalEquivOpenUnitInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closedUnitIntervalEquivOpenUnitInterval

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.openUnitIntervalEquivReal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms openUnitIntervalEquivReal

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.unit_intervals_equipotent_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unit_intervals_equipotent_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.unit_open_interval_nondegenerate_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unit_open_interval_nondegenerate_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4
