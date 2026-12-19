-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.WeierstrassMonotoneConvergence

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Theorem: Alternating Series Test (Leibniz's Criterion)
# Markdown Proof: [[Proof of Alternating Series Test]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Indexed from 0 in Lean (`∑_{k=0}^n (-1)^k y_k`), matching the packet specification.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Core Definitions

/-- The `n`-th partial sum `s_n = ∑_{k=0}^n (-1)^k y_k` of the alternating series. -/
def altPartialSum (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * y k

private lemma altPartialSum_succ (y : ℕ → ℝ) (n : ℕ) :
    altPartialSum y (n + 1) = altPartialSum y n + (-1 : ℝ) ^ (n + 1) * y (n + 1) := by
  simp [altPartialSum, Finset.sum_range_succ]

-- Zone 5: Primary Target Theorem

/--
Theorem: Alternating Series Test (Leibniz's Criterion).
If `y : ℕ → ℝ` is antitone (nonincreasing), nonnegative (`∀ n, 0 ≤ y n`), and
tends to `0`, then the alternating partial sums `s_n = ∑_{k=0}^n (-1)^k y_k`
converge to a real limit `s` satisfying the truncation error bound
`|s - s_n| ≤ y (n + 1)` for all `n : ℕ`.
-/
theorem alternating_series_test
    (y : ℕ → ℝ)
    (h_anti : Antitone y)
    (h_nonneg : ∀ n : ℕ, 0 ≤ y n)
    (h_tendsto : Filter.Tendsto y Filter.atTop (nhds 0)) :
    ∃ s : ℝ,
      Filter.Tendsto (altPartialSum y) Filter.atTop (nhds s) ∧
      ∀ n : ℕ, |s - altPartialSum y n| ≤ y (n + 1) := by
  let e : ℕ → ℝ := fun m => altPartialSum y (2 * m)
  let o : ℕ → ℝ := fun m => altPartialSum y (2 * m + 1)
  have h_eo : ∀ m : ℕ, o m = e m - y (2 * m + 1) := by
    intro m
    simp only [e, o, altPartialSum_succ]
    have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hpow]
    ring
  have h_oe_le : ∀ m : ℕ, o m ≤ e m := by
    intro m
    rw [h_eo m]
    linarith [h_nonneg (2 * m + 1)]
  have h_e_step : ∀ m : ℕ, e (m + 1) ≤ e m := by
    intro m
    simp only [e]
    have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h1, altPartialSum_succ, altPartialSum_succ]
    have hpow1 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      rw [pow_add, hpow1]
      norm_num
    rw [hpow1, hpow2]
    have hle : y (2 * m + 1 + 1) ≤ y (2 * m + 1) := h_anti (by omega)
    linarith
  have h_o_step : ∀ m : ℕ, o m ≤ o (m + 1) := by
    intro m
    simp only [o]
    have h1 : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
    have h2 : 2 * m + 2 = (2 * m + 1) + 1 := by omega
    rw [h1, altPartialSum_succ y (2 * m + 2), h2, altPartialSum_succ y (2 * m + 1)]
    have hpow1 : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
      have hpow0 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_add, pow_mul]
        norm_num
      rw [pow_add, hpow0]
      norm_num
    have hpow2 : (-1 : ℝ) ^ (2 * m + 2 + 1) = -1 := by
      rw [h2, pow_add, hpow1]
      norm_num
    rw [hpow1, hpow2]
    have hle : y (2 * m + 2 + 1) ≤ y (2 * m + 1 + 1) := h_anti (by omega)
    linarith
  have h_e_anti : Antitone e := antitone_nat_of_succ_le h_e_step
  have h_o_mono : Monotone o := monotone_nat_of_le_succ h_o_step
  have h_nested : ∀ m : ℕ, o 0 ≤ o m ∧ o m ≤ e m ∧ e m ≤ e 0 := by
    intro m
    exact ⟨h_o_mono (Nat.zero_le m), h_oe_le m, h_e_anti (Nat.zero_le m)⟩
  have h_e_bdd : BddBelow (Set.range e) := by
    refine ⟨o 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hm := h_nested m
    linarith
  have h_o_bdd : BddAbove (Set.range o) := by
    refine ⟨e 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hm := h_nested m
    linarith
  rcases (weierstrass_monotone_nonincreasing e h_e_anti).mpr h_e_bdd with ⟨Le, hLe⟩
  rcases (weierstrass_monotone_nondecreasing o h_o_mono).mpr h_o_bdd with ⟨Lo, hLo⟩
  have h_diff_tendsto : Filter.Tendsto (fun m => e m - o m) Filter.atTop (nhds (Le - Lo)) := by
    rw [Metric.tendsto_atTop] at hLe hLo ⊢
    intro ε hε
    rcases hLe (ε / 2) (by linarith) with ⟨N₁, hN₁⟩
    rcases hLo (ε / 2) (by linarith) with ⟨N₂, hN₂⟩
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    have h1 : |e m - Le| < ε / 2 := by
      simpa [Real.dist_eq] using hN₁ m (le_trans (le_max_left _ _) hm)
    have h2 : |o m - Lo| < ε / 2 := by
      simpa [Real.dist_eq] using hN₂ m (le_trans (le_max_right _ _) hm)
    rw [Real.dist_eq]
    calc
      |(e m - o m) - (Le - Lo)| = |(e m - Le) - (o m - Lo)| := by ring_nf
      _ ≤ |e m - Le| + |o m - Lo| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := by ring
  have h_y_odd_tendsto : Filter.Tendsto (fun m => y (2 * m + 1)) Filter.atTop (nhds 0) :=
    h_tendsto.comp (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
      (fun b => ⟨b, by omega⟩))
  have h_eq_fn : (fun m => e m - o m) = (fun m => y (2 * m + 1)) := by
    funext m
    rw [h_eo m]
    ring
  rw [h_eq_fn] at h_diff_tendsto
  have h_L_eq : Le - Lo = 0 := tendsto_nhds_unique h_diff_tendsto h_y_odd_tendsto
  have hLo_eq_Le : Lo = Le := by linarith
  subst hLo_eq_Le
  refine ⟨Lo, ?_, ?_⟩
  · -- Combine even and odd subsequences into full convergence
    rw [Metric.tendsto_atTop] at hLe hLo ⊢
    intro ε hε
    rcases hLe ε hε with ⟨N₁, hN₁⟩
    rcases hLo ε hε with ⟨N₂, hN₂⟩
    refine ⟨max (2 * N₁) (2 * N₂ + 1), fun n hn => ?_⟩
    by_cases hpar : n % 2 = 0
    · have hk : n = 2 * (n / 2) := by omega
      have hge : N₁ ≤ n / 2 := by omega
      rw [hk]
      exact hN₁ (n / 2) hge
    · have hk : n = 2 * (n / 2) + 1 := by omega
      have hge : N₂ ≤ n / 2 := by omega
      rw [hk]
      exact hN₂ (n / 2) hge
  · -- Truncation error bound: |s - s_n| ≤ y (n + 1)
    have h_o_le_s : ∀ m : ℕ, o m ≤ Lo := fun m =>
      ge_of_tendsto hLo (Filter.eventually_atTop.mpr ⟨m, fun _ hk => h_o_mono hk⟩)
    have h_s_le_e : ∀ m : ℕ, Lo ≤ e m := fun m =>
      le_of_tendsto hLe (Filter.eventually_atTop.mpr ⟨m, fun _ hk => h_e_anti hk⟩)
    intro n
    by_cases hpar : n % 2 = 0
    · let m := n / 2
      have hn : n = 2 * m := by omega
      rw [hn]
      have h_low : o m ≤ Lo := h_o_le_s m
      have h_high : Lo ≤ e m := h_s_le_e m
      have h_diff : e m - o m = y (2 * m + 1) := by rw [h_eo m]; ring
      change |Lo - e m| ≤ y (2 * m + 1)
      rw [abs_le]
      constructor <;> linarith
    · let m := n / 2
      have hn : n = 2 * m + 1 := by omega
      rw [hn]
      have h_low : o m ≤ Lo := h_o_le_s m
      have h_high : Lo ≤ e (m + 1) := h_s_le_e (m + 1)
      have h_step : e (m + 1) - o m = y (2 * m + 2) := by
        simp only [e, o]
        have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [h1, altPartialSum_succ]
        have hpow : (-1 : ℝ) ^ (2 * m + 1 + 1) = 1 := by
          have hpow0 : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
            rw [pow_add, pow_mul]
            norm_num
          rw [pow_add, hpow0]
          norm_num
        rw [hpow]
        ring
      change |Lo - o m| ≤ y (2 * m + 1 + 1)
      have h_idx : 2 * m + 1 + 1 = 2 * m + 2 := by omega
      rw [h_idx, abs_le]
      constructor <;> linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `alternating_series_test` are jointly satisfiable
by the classical alternating harmonic sequence `y n = 1 / (n + 1)`.
-/
lemma alternating_series_test_witness :
    ∃ y : ℕ → ℝ,
      Antitone y ∧
      (∀ n : ℕ, 0 ≤ y n) ∧
      Filter.Tendsto y Filter.atTop (nhds 0) ∧
      (∃ s : ℝ,
        Filter.Tendsto (altPartialSum y) Filter.atTop (nhds s) ∧
        ∀ n : ℕ, |s - altPartialSum y n| ≤ y (n + 1)) := by
  let y : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have h_anti : Antitone y := by
    intro m n hmn
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h_le : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    exact one_div_le_one_div_of_le hm_pos h_le
  have h_nonneg : ∀ n : ℕ, 0 ≤ y n := fun n => by positivity
  have h_tendsto : Filter.Tendsto y Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (h_nonneg n)]
    have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_lt : 1 / ε < (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    rw [div_lt_iff₀ h_pos]
    have := (div_lt_iff₀ hε).mp h_lt
    linarith
  exact ⟨y, h_anti, h_nonneg, h_tendsto, alternating_series_test y h_anti h_nonneg h_tendsto⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.alternating_series_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alternating_series_test

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.alternating_series_test_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alternating_series_test_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
