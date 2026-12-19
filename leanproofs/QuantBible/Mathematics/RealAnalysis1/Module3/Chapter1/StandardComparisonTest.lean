-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.NonNegativeSeriesConvergence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Theorem: Standard Comparison Test
# Markdown Proof: [[Proof of the Standard Comparison Test]]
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

/-- Partial sum difference bound for tail comparison: if `a k ≤ b k` for all `k > N`,
then for all `n ≥ N + 1`, `partialSum a n - partialSum a (N + 1) ≤ partialSum b n - partialSum b (N + 1)`. -/
lemma partialSum_tail_le
    (a b : ℕ → ℝ) (N : ℕ)
    (h_le : ∀ k : ℕ, N < k → a k ≤ b k) :
    ∀ n : ℕ, N + 1 ≤ n →
      partialSum a n - partialSum a (N + 1) ≤ partialSum b n - partialSum b (N + 1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases h_eq : m + 1 = N + 1
    · rw [h_eq]; linarith
    · have hm : N + 1 ≤ m := by omega
      have h_ih := ih hm
      have h_step : a m ≤ b m := h_le m (by omega)
      unfold partialSum at h_ih ⊢
      rw [Finset.sum_range_succ a m, Finset.sum_range_succ b m]
      linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Standard Comparison Test (Convergence part):
Let `∑ a_n` and `∑ b_n` be two series with non-negative terms (`0 ≤ a_n`, `0 ≤ b_n` for all `n`),
and suppose there exists `N` such that `a_n ≤ b_n` for all `n > N`.
If `∑ b_n` converges, then `∑ a_n` converges.
-/
theorem standard_comparison_test_conv
    (a b : ℕ → ℝ) (N : ℕ)
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a n)
    (hb_nonneg : ∀ n : ℕ, 0 ≤ b n)
    (h_le : ∀ n : ℕ, N < n → a n ≤ b n)
    (hb_conv : ∃ T : ℝ, Filter.Tendsto (partialSum b) Filter.atTop (nhds T)) :
    ∃ S : ℝ, Filter.Tendsto (partialSum a) Filter.atTop (nhds S) := by
  rw [non_negative_series_convergence a ha_nonneg]
  have hb_bdd : BddAbove (Set.range (partialSum b)) :=
    (non_negative_series_convergence b hb_nonneg).mp hb_conv
  rcases hb_bdd with ⟨T, hT⟩
  have hS_mono : Monotone (partialSum a) := partialSum_monotone a ha_nonneg
  have h_bound_ge : ∀ n : ℕ, N + 1 ≤ n →
      partialSum a n ≤ partialSum a (N + 1) + T := by
    intro n hn
    have h_tail := partialSum_tail_le a b N h_le n hn
    have hTn : partialSum b n ≤ T := hT ⟨n, rfl⟩
    have hT0 : 0 ≤ partialSum b (N + 1) := by
      unfold partialSum
      exact Finset.sum_nonneg (fun k _ => hb_nonneg k)
    linarith
  refine ⟨partialSum a (N + 1) + T, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : N + 1 ≤ n
  · exact h_bound_ge n hn
  · have h_le_N : n ≤ N + 1 := by omega
    have h_mono : partialSum a n ≤ partialSum a (N + 1) := hS_mono h_le_N
    have h_base := h_bound_ge (N + 1) le_rfl
    linarith

/--
Standard Comparison Test (Divergence part):
Let `∑ a_n` and `∑ b_n` be two series with non-negative terms (`0 ≤ a_n`, `0 ≤ b_n` for all `n`),
and suppose there exists `N` such that `a_n ≤ b_n` for all `n > N`.
If `∑ a_n` diverges, then `∑ b_n` diverges.
-/
theorem standard_comparison_test_div
    (a b : ℕ → ℝ) (N : ℕ)
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a n)
    (hb_nonneg : ∀ n : ℕ, 0 ≤ b n)
    (h_le : ∀ n : ℕ, N < n → a n ≤ b n)
    (ha_div : ¬ ∃ S : ℝ, Filter.Tendsto (partialSum a) Filter.atTop (nhds S)) :
    ¬ ∃ T : ℝ, Filter.Tendsto (partialSum b) Filter.atTop (nhds T) := by
  intro hb_conv
  exact ha_div (standard_comparison_test_conv a b N ha_nonneg hb_nonneg h_le hb_conv)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas

/--
Certifies that the premises of `standard_comparison_test_conv` are jointly satisfiable
by `a n = (1 / 2) ^ (n + 1)` and `b n = (1 / 2) ^ n` with `N = 0`.
-/
lemma standard_comparison_test_witness :
    ∃ (a b : ℕ → ℝ) (N : ℕ),
      (∀ n : ℕ, 0 ≤ a n) ∧
      (∀ n : ℕ, 0 ≤ b n) ∧
      (∀ n : ℕ, N < n → a n ≤ b n) ∧
      (∃ T : ℝ, Filter.Tendsto (partialSum b) Filter.atTop (nhds T)) ∧
      0 < a 0 := by
  let a : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ (n + 1)
  let b : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  refine ⟨a, b, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; dsimp [a]; positivity
  · intro n; dsimp [b]; positivity
  · intro n _
    dsimp [a, b]
    rw [pow_succ]
    have h_pos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    linarith
  · rw [non_negative_series_convergence b (fun n => by dsimp [b]; positivity)]
    refine ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h_bound : ∀ m : ℕ, partialSum b m ≤ 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero => simp [partialSum]
      | succ m ih =>
        unfold partialSum at ih ⊢
        rw [Finset.sum_range_succ]
        have h_pow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) := pow_succ _ _
        dsimp [b]
        linarith
    have h_pos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
    linarith [h_bound n]
  · dsimp [a]; norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.standard_comparison_test_conv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms standard_comparison_test_conv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.standard_comparison_test_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms standard_comparison_test_div

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.standard_comparison_test_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms standard_comparison_test_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
