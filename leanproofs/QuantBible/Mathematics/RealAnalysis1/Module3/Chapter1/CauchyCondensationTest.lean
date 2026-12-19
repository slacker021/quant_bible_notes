-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.NonNegativeSeriesConvergence
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.GeometricSequences
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Proposition: Cauchy Condensation Test; Corollary: Convergence of the Dirichlet p-Series
# Markdown Proof: [[Proof of the Cauchy Condensation Test]]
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

-- Zone 3: Local Definitions

/-- The `k`-th term `2 ^ k * a (2 ^ k)` of the condensed series associated to `a`. -/
def condensedTerm (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ k * a (2 ^ k)

-- Zone 4: Helper Lemmas

private lemma partialSum_split_add (f : ℕ → ℝ) (m n : ℕ) :
    partialSum f (m + n) = partialSum f m + ∑ j ∈ Finset.range n, f (m + j) := by
  unfold partialSum
  rw [Finset.sum_range_add]

/-- Dyadic upper bound used in the sufficiency direction of the Cauchy Condensation Test. -/
private lemma partialSum_le_condensed_upper
    (a : ℕ → ℝ)
    (h_anti : AntitoneOn a {n : ℕ | 1 ≤ n}) :
    ∀ k : ℕ,
      partialSum (fun n => a (n + 1)) (2 ^ (k + 1) - 1) ≤
        partialSum (condensedTerm a) (k + 1) := by
  intro k
  induction k with
  | zero =>
    simp [partialSum, condensedTerm]
  | succ k ih =>
    have h_split_idx : 2 ^ (k + 1 + 1) - 1 = (2 ^ (k + 1) - 1) + 2 ^ (k + 1) := by
      have h_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
      rw [pow_succ (2 : ℕ) (k + 1)]
      omega
    rw [h_split_idx, partialSum_split_add]
    have h_block :
        ∑ j ∈ Finset.range (2 ^ (k + 1)), a ((2 ^ (k + 1) - 1) + j + 1) ≤
          condensedTerm a (k + 1) := by
      calc ∑ j ∈ Finset.range (2 ^ (k + 1)), a ((2 ^ (k + 1) - 1) + j + 1)
          ≤ ∑ _j ∈ Finset.range (2 ^ (k + 1)), a (2 ^ (k + 1)) := by
            apply Finset.sum_le_sum
            intro j _
            have h_pos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
            apply h_anti
            · change 1 ≤ 2 ^ (k + 1); exact h_pos
            · change 1 ≤ (2 ^ (k + 1) - 1) + j + 1; omega
            · omega
        _ = (2 ^ (k + 1) : ℕ) * a (2 ^ (k + 1)) := by simp
        _ = condensedTerm a (k + 1) := by simp [condensedTerm]
    have h_rhs :
        partialSum (condensedTerm a) (k + 1 + 1) =
          partialSum (condensedTerm a) (k + 1) + condensedTerm a (k + 1) := by
      unfold partialSum
      rw [Finset.sum_range_succ]
    linarith

/-- Dyadic lower bound used in the necessity direction of the Cauchy Condensation Test. -/
private lemma condensed_le_two_mul_partialSum
    (a : ℕ → ℝ)
    (h_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n)
    (h_anti : AntitoneOn a {n : ℕ | 1 ≤ n}) :
    ∀ k : ℕ,
      partialSum (condensedTerm a) (k + 1) ≤
        2 * partialSum (fun n => a (n + 1)) (2 ^ k) := by
  intro k
  induction k with
  | zero =>
    have h0 : 0 ≤ a 1 := h_nonneg 1 le_rfl
    simp [partialSum, condensedTerm]
    linarith
  | succ k ih =>
    have h_lhs :
        partialSum (condensedTerm a) (k + 1 + 1) =
          partialSum (condensedTerm a) (k + 1) + condensedTerm a (k + 1) := by
      unfold partialSum
      rw [Finset.sum_range_succ]
    have h_split_idx : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [pow_succ (2 : ℕ) k]
      omega
    have h_rhs_split :
        partialSum (fun n => a (n + 1)) (2 ^ (k + 1)) =
          partialSum (fun n => a (n + 1)) (2 ^ k) +
            ∑ j ∈ Finset.range (2 ^ k), a (2 ^ k + j + 1) := by
      rw [h_split_idx, partialSum_split_add]
    have h_block :
        (2 : ℝ) ^ k * a (2 ^ (k + 1)) ≤
          ∑ j ∈ Finset.range (2 ^ k), a (2 ^ k + j + 1) := by
      calc (2 : ℝ) ^ k * a (2 ^ (k + 1))
          = ∑ _j ∈ Finset.range (2 ^ k), a (2 ^ (k + 1)) := by simp
        _ ≤ ∑ j ∈ Finset.range (2 ^ k), a (2 ^ k + j + 1) := by
            apply Finset.sum_le_sum
            intro j hj
            have hj_lt : j < 2 ^ k := Finset.mem_range.mp hj
            apply h_anti
            · change 1 ≤ 2 ^ k + j + 1; omega
            · change 1 ≤ 2 ^ (k + 1); exact Nat.one_le_two_pow
            · omega
    have h_term : condensedTerm a (k + 1) = 2 * ((2 : ℝ) ^ k * a (2 ^ (k + 1))) := by
      unfold condensedTerm
      rw [pow_succ (2 : ℝ) k]
      ring
    linarith

/-- For a positive base `r > 0`, the geometric series `∑ r ^ k` converges iff `r < 1`. -/
private lemma geometric_series_converges_iff_of_pos {r : ℝ} (hr_pos : 0 < r) :
    (∃ s : ℝ, Filter.Tendsto (partialSum (fun k => r ^ k)) Filter.atTop (nhds s)) ↔ r < 1 := by
  have h_nonneg : ∀ k : ℕ, 0 ≤ r ^ k := fun k => pow_nonneg hr_pos.le k
  rw [non_negative_series_convergence (fun k => r ^ k) h_nonneg]
  constructor
  · rintro ⟨M, hM⟩
    by_contra h_not_lt
    have h_ge : 1 ≤ r := le_of_not_gt h_not_lt
    have h_ge_n : ∀ n : ℕ, (n : ℝ) ≤ partialSum (fun k => r ^ k) n := by
      intro n
      calc (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range n, r ^ k := by
            apply Finset.sum_le_sum
            intro k _
            exact one_le_pow₀ h_ge
    rcases exists_nat_gt M with ⟨N, hN⟩
    have h_bound : partialSum (fun k => r ^ k) N ≤ M := hM ⟨N, rfl⟩
    linarith [h_ge_n N]
  · intro hr_lt
    refine ⟨(1 - r)⁻¹, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h_ne : r ≠ 1 := ne_of_lt hr_lt
    have h_sub_pos : 0 < 1 - r := sub_pos.mpr hr_lt
    have h_sum : partialSum (fun k => r ^ k) n = (1 - r ^ n) / (1 - r) := by
      induction n with
      | zero => simp [partialSum]
      | succ n ih =>
        unfold partialSum at ih ⊢
        rw [Finset.sum_range_succ, ih, pow_succ]
        field_simp [sub_ne_zero.mpr h_ne.symm]
        ring
    rw [h_sum]
    have h_pow_nonneg : 0 ≤ r ^ n := h_nonneg n
    calc (1 - r ^ n) / (1 - r)
        ≤ 1 / (1 - r) := by
          apply div_le_div_of_nonneg_right _ h_sub_pos.le
          linarith
      _ = (1 - r)⁻¹ := one_div (1 - r)

-- Zone 5: Primary Target Theorems

/--
Proposition (Cauchy Condensation Test):
Let `a : ℕ → ℝ` be non-negative and monotonically nonincreasing on `{n | 1 ≤ n}`.
Then the series `∑_{n=1}^∞ a_n` converges if and only if the condensed series
`∑_{k=0}^∞ 2^k a_{2^k}` converges.
-/
theorem cauchy_condensation_test
    (a : ℕ → ℝ)
    (h_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n)
    (h_anti : AntitoneOn a {n : ℕ | 1 ≤ n}) :
    (∃ s : ℝ, Filter.Tendsto (partialSum (fun n => a (n + 1))) Filter.atTop (nhds s)) ↔
      (∃ t : ℝ, Filter.Tendsto (partialSum (condensedTerm a)) Filter.atTop (nhds t)) := by
  have h_shift_nonneg : ∀ n : ℕ, 0 ≤ a (n + 1) := fun n => h_nonneg (n + 1) (Nat.succ_pos n)
  have h_cond_nonneg : ∀ k : ℕ, 0 ≤ condensedTerm a k := by
    intro k
    unfold condensedTerm
    exact mul_nonneg (by positivity) (h_nonneg (2 ^ k) Nat.one_le_two_pow)
  rw [non_negative_series_convergence (fun n => a (n + 1)) h_shift_nonneg,
      non_negative_series_convergence (condensedTerm a) h_cond_nonneg]
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨2 * L, ?_⟩
    rintro _ ⟨m, rfl⟩
    cases m with
    | zero =>
      have h0 : 0 ≤ partialSum (fun n => a (n + 1)) 1 := by
        simp [partialSum, h_nonneg 1 le_rfl]
      have h1 : partialSum (fun n => a (n + 1)) 1 ≤ L := hL ⟨1, rfl⟩
      simp [partialSum]
      linarith
    | succ k =>
      have h_le := condensed_le_two_mul_partialSum a h_nonneg h_anti k
      have h_bd : partialSum (fun n => a (n + 1)) (2 ^ k) ≤ L := hL ⟨2 ^ k, rfl⟩
      linarith
  · rintro ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h_mono := partialSum_monotone (fun m => a (m + 1)) h_shift_nonneg
    have hn_le : n ≤ 2 ^ (n + 1) - 1 := by
      have h_lt : n < 2 ^ n := Nat.lt_two_pow_self
      have h_le : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      omega
    calc partialSum (fun m => a (m + 1)) n
        ≤ partialSum (fun m => a (m + 1)) (2 ^ (n + 1) - 1) := h_mono hn_le
      _ ≤ partialSum (condensedTerm a) (n + 1) := partialSum_le_condensed_upper a h_anti n
      _ ≤ M := hM ⟨n + 1, rfl⟩

/--
Corollary (Convergence of the Dirichlet `p`-Series):
For any real number `p : ℝ`, the `p`-series `∑_{n=1}^∞ 1 / n^p` converges
if and only if `1 < p`.
-/
theorem p_series_converges_iff (p : ℝ) :
    (∃ s : ℝ,
      Filter.Tendsto
        (partialSum (fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ p))
        Filter.atTop (nhds s)) ↔
      1 < p := by
  by_cases hp : p ≤ 0
  · constructor
    · intro h_conv
      have h_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ p := by
        intro n; positivity
      rcases (non_negative_series_convergence _ h_nonneg).mp h_conv with ⟨M, hM⟩
      have h_ge_one : ∀ n : ℕ, (1 : ℝ) ≤ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ p := by
        intro n
        have hn_ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
        have h_pow_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ p := by positivity
        have h_pow_le : ((n + 1 : ℕ) : ℝ) ^ p ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hn_ge hp
        rw [le_div_iff₀ h_pow_pos, one_mul]
        exact h_pow_le
      have h_ge_n : ∀ n : ℕ, (n : ℝ) ≤ partialSum (fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ p) n := by
        intro n
        calc (n : ℝ) = ∑ _k ∈ Finset.range n, (1 : ℝ) := by simp
          _ ≤ ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ p := by
              apply Finset.sum_le_sum
              intro k _
              exact h_ge_one k
      rcases exists_nat_gt M with ⟨N, hN⟩
      have h_bd : partialSum (fun k => (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ p) N ≤ M := hM ⟨N, rfl⟩
      linarith [h_ge_n N]
    · intro h_gt
      linarith
  · push Not at hp
    let a : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ) ^ p
    have h_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ a n := by
      intro n _
      dsimp [a]
      positivity
    have h_anti : AntitoneOn a {n : ℕ | 1 ≤ n} := by
      intro m hm n _ hmn
      dsimp [a]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
      have h_rpow_le : (m : ℝ) ^ p ≤ (n : ℝ) ^ p :=
        Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hmn) hp.le
      exact div_le_div_of_nonneg_left (by norm_num) (Real.rpow_pos_of_pos hm_pos p) h_rpow_le
    rw [show (fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ p) = (fun n => a (n + 1)) from rfl]
    rw [cauchy_condensation_test a h_nonneg h_anti]
    have h_cond_eq : condensedTerm a = fun k : ℕ => ((2 : ℝ) ^ (1 - p)) ^ k := by
      funext k
      dsimp [condensedTerm, a]
      rw [Nat.cast_pow, Nat.cast_ofNat]
      rw [← Real.rpow_natCast (2 : ℝ) k]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 - p)) k]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_mul]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    rw [h_cond_eq]
    rw [geometric_series_converges_iff_of_pos (Real.rpow_pos_of_pos (by norm_num) (1 - p))]
    have h_iff : (2 : ℝ) ^ (1 - p) < 1 ↔ 1 - p < 0 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_left_iff (by norm_num)
    rw [h_iff]
    constructor <;> intro h <;> linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the `p`-series converges for `p = 2` (so the premises of
`cauchy_condensation_test` and `p_series_converges_iff` are jointly inhabited).
-/
lemma cauchy_condensation_witness :
    ∃ s : ℝ,
      Filter.Tendsto
        (partialSum (fun n => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)))
        Filter.atTop (nhds s) :=
  (p_series_converges_iff 2).mpr (by norm_num)

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.cauchy_condensation_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_condensation_test

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.p_series_converges_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms p_series_converges_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.cauchy_condensation_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_condensation_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
