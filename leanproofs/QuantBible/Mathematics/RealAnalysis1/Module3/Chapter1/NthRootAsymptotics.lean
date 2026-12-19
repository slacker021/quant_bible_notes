-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.WeierstrassMonotoneConvergence
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.EulersNumber
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ArithmeticPropertiesOfLimits

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Corollary: Asymptotics of n-th Roots
# Markdown Proof: [[Proof of Corollary of the Weierstrass Theorem]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Corollary 2 is proved first because Corollary 1 invokes `lim_{n→∞} 2^(1/n) = 1`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Auxiliary Lemmas

/--
From `L ≥ 1` and `L = √L`, it follows that `L = 1`.
-/
private lemma eq_one_of_eq_sqrt {L : ℝ} (hL : 1 ≤ L) (h_eq : L = Real.sqrt L) : L = 1 := by
  have hsq : L ^ 2 = L := by
    calc
      L ^ 2 = (Real.sqrt L) ^ 2 := by rw [← h_eq]
      _ = L := Real.sq_sqrt (by linarith)
  have hfac : L * (L - 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h0 | h1
  · linarith
  · linarith

-- Zone 5: Primary Target Theorems

/--
Corollary 2 (Case `a > 1`): For any real `a > 1`, `lim_{n→∞} a^(1/n) = 1`.
Proved via the Weierstrass Monotone Convergence Theorem on `x_n = a^(1/(n+1))`.
-/
theorem tendsto_rpow_inv_nat_of_gt_one {a : ℝ} (ha : 1 < a) :
    Filter.Tendsto (fun n : ℕ => a ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  have ha_pos : 0 < a := by linarith
  let x : ℕ → ℝ := fun n => a ^ (((n + 1 : ℕ) : ℝ)⁻¹)
  have hx_ge_one : ∀ n : ℕ, 1 ≤ x n := by
    intro n
    exact Real.one_le_rpow (le_of_lt ha) (by positivity)
  have hx_anti : Antitone x := by
    intro m n hmn
    have h_exp : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ := by
      apply inv_anti₀
      · positivity
      · exact_mod_cast Nat.add_le_add_right hmn 1
    exact Real.rpow_le_rpow_of_exponent_le (le_of_lt ha) h_exp
  have hx_bdd : BddBelow (Set.range x) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hx_ge_one n
  rcases (weierstrass_monotone_nonincreasing x hx_anti).mpr hx_bdd with ⟨L, hL_tendsto⟩
  have hL_ge_one : 1 ≤ L :=
    ge_of_tendsto hL_tendsto (Filter.Eventually.of_forall hx_ge_one)
  -- Consider the subsequence x (2*n + 1) = a^(1/(2*(n+1))) = √(x n)
  have h_sub : Filter.Tendsto (fun n : ℕ => x (2 * n + 1)) Filter.atTop (nhds L) := by
    refine hL_tendsto.comp ?_
    refine Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => by omega⟩
  have h_eq_sqrt_seq : ∀ n : ℕ, x (2 * n + 1) = Real.sqrt (x n) := by
    intro n
    dsimp only [x]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt ha_pos)]
    congr 1
    push_cast
    field_simp
    ring
  have h_sqrt_tendsto : Filter.Tendsto (fun n : ℕ => Real.sqrt (x n)) Filter.atTop (nhds (Real.sqrt L)) :=
    (Real.continuous_sqrt.tendsto L).comp hL_tendsto
  have h_sub_eq : (fun n : ℕ => x (2 * n + 1)) = (fun n : ℕ => Real.sqrt (x n)) :=
    funext h_eq_sqrt_seq
  rw [h_sub_eq] at h_sub
  have hL_eq_sqrt : L = Real.sqrt L := tendsto_nhds_unique h_sub h_sqrt_tendsto
  have hL_eq_one : L = 1 := eq_one_of_eq_sqrt hL_ge_one hL_eq_sqrt
  rw [hL_eq_one] at hL_tendsto
  -- Shift index from `n + 1` back to `n`
  have h_shift : Filter.Tendsto (fun n : ℕ => x (n - 1)) Filter.atTop (nhds 1) := by
    refine hL_tendsto.comp ?_
    refine Filter.tendsto_atTop_atTop.mpr fun N => ⟨N + 1, fun n hn => by omega⟩
  refine h_shift.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  dsimp only [x]
  rw [show n - 1 + 1 = n by omega]

/--
Corollary 2 (Asymptotics of `a^(1/n)` for `a > 0`):
For every positive real constant `a > 0`, `lim_{n→∞} a^(1/n) = 1`.
-/
theorem tendsto_rpow_inv_nat_const {a : ℝ} (ha : 0 < a) :
    Filter.Tendsto (fun n : ℕ => a ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  rcases lt_trichotomy a 1 with h_lt | h_eq | h_gt
  · -- Case 3: 0 < a < 1, set b = a⁻¹ > 1
    have hb : 1 < a⁻¹ := one_lt_inv₀ ha |>.mpr h_lt
    have hb_lim : Filter.Tendsto (fun n : ℕ => (a⁻¹) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) :=
      tendsto_rpow_inv_nat_of_gt_one hb
    have h_inv : Filter.Tendsto (fun n : ℕ => ((a⁻¹) ^ ((n : ℝ)⁻¹))⁻¹) Filter.atTop (nhds 1⁻¹) :=
      hb_lim.inv₀ one_ne_zero
    rw [inv_one] at h_inv
    refine h_inv.congr fun n => ?_
    rw [Real.inv_rpow (le_of_lt ha), inv_inv]
  · -- Case 2: a = 1
    rw [h_eq]
    simpa only [Real.one_rpow] using tendsto_const_nhds
  · -- Case 1: a > 1
    exact tendsto_rpow_inv_nat_of_gt_one h_gt

/--
Corollary 1 (Asymptotics of `n^(1/n)`):
`lim_{n→∞} n^(1/n) = 1`.
Proved via the Weierstrass Monotone Convergence Theorem using `(1 + 1/n)^n < 3`
and Corollary 2 for `a = 2`.
-/
theorem tendsto_nat_rpow_inv_nat :
    Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  -- Use the shifted sequence y k = (k + 3)^(1 / (k + 3)), which is antitone for all k : ℕ.
  let y : ℕ → ℝ := fun k => ((k + 3 : ℕ) : ℝ) ^ (((k + 3 : ℕ) : ℝ)⁻¹)
  have hy_ge_one : ∀ k : ℕ, 1 ≤ y k := by
    intro k
    have h_base : (1 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 3)
    exact Real.one_le_rpow h_base (by positivity)
  have h_step : ∀ k : ℕ, y (k + 1) ≤ y k := by
    intro k
    set m : ℕ := k + 3
    have hm_ge_3 : 3 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    -- From Euler's number upper bound: (1 + 1/m)^m < 3 ≤ m
    have h_euler_lt : (1 + 1 / (m : ℝ)) ^ m < 3 := by
      have h_eq : eulerSeq (m - 1) = (1 + 1 / (m : ℝ)) ^ m := by
        dsimp only [eulerSeq]
        have hm_sub : m - 1 + 1 = m := by omega
        rw [hm_sub]
        have hm_cast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_sub
        rw [hm_cast]
      rw [← h_eq]
      exact eulerSeq_lt_three (m - 1)
    have h_lt_m : (1 + 1 / (m : ℝ)) ^ m < (m : ℝ) :=
      lt_of_lt_of_le h_euler_lt (by exact_mod_cast hm_ge_3)
    -- Rewrite (1 + 1/m)^m = (m+1)^m / m^m to get (m+1)^m ≤ m^(m+1)
    have h_pow_ineq : (((m + 1 : ℕ) : ℝ)) ^ m ≤ (m : ℝ) ^ (m + 1) := by
      have h_div : (1 + 1 / (m : ℝ)) ^ m = (((m + 1 : ℕ) : ℝ)) ^ m / (m : ℝ) ^ m := by
        rw [← div_pow]
        congr 1
        push_cast
        field_simp [ne_of_gt hm_pos]
      rw [h_div] at h_lt_m
      have hm_pow_pos : (0 : ℝ) < (m : ℝ) ^ m := pow_pos hm_pos m
      have h_mul : (((m + 1 : ℕ) : ℝ)) ^ m < (m : ℝ) * (m : ℝ) ^ m :=
        (div_lt_iff₀ hm_pow_pos).mp h_lt_m
      exact le_of_lt (by simpa [pow_succ'] using h_mul)
    -- Raise both sides to the positive power 1 / (m * (m + 1))
    have h_exp_nonneg : (0 : ℝ) ≤ ((m : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ := by positivity
    have h_rpow := Real.rpow_le_rpow (by positivity) h_pow_ineq h_exp_nonneg
    dsimp only [y]
    change (((m + 1 : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) ≤ (m : ℝ) ^ ((m : ℝ)⁻¹)
    have h_lhs : ((((m + 1 : ℕ) : ℝ)) ^ m) ^ ((m : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ =
        (((m + 1 : ℕ) : ℝ)) ^ (((m + 1 : ℕ) : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm1_pos)]
      congr 1
      field_simp [ne_of_gt hm_pos]
    have h_rhs : ((m : ℝ) ^ (m + 1)) ^ ((m : ℝ) * ((m + 1 : ℕ) : ℝ))⁻¹ =
        (m : ℝ) ^ ((m : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hm_pos)]
      congr 1
      push_cast
      field_simp [ne_of_gt hm_pos, ne_of_gt (by positivity : (0 : ℝ) < (m : ℝ) + 1)]
    rwa [h_lhs, h_rhs] at h_rpow
  have hy_anti : Antitone y := antitone_nat_of_succ_le h_step
  have hy_bdd : BddBelow (Set.range y) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hy_ge_one k
  rcases (weierstrass_monotone_nonincreasing y hy_anti).mpr hy_bdd with ⟨L, hL_tendsto⟩
  have hL_ge_one : 1 ≤ L :=
    ge_of_tendsto hL_tendsto (Filter.Eventually.of_forall hy_ge_one)
  -- Consider the even subsequence y (2*k + 3) = (2*(k+3))^(1/(2*(k+3))) = √(2^(1/(k+3))) * √(y k)
  have h_sub : Filter.Tendsto (fun k : ℕ => y (2 * k + 3)) Filter.atTop (nhds L) := by
    refine hL_tendsto.comp ?_
    refine Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun k hk => by omega⟩
  have h_eq_prod : ∀ k : ℕ,
      y (2 * k + 3) = Real.sqrt ((2 : ℝ) ^ (((k + 3 : ℕ) : ℝ)⁻¹)) * Real.sqrt (y k) := by
    intro k
    dsimp only [y]
    have hm_pos : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := by positivity
    have h_idx : 2 * k + 3 + 3 = 2 * (k + 3) := by omega
    rw [h_idx]
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_mul (le_of_lt hm_pos)]
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hm_pos)]
    congr 1
    · push_cast; field_simp
    · push_cast; field_simp
  have h_two_shift : Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (((k + 3 : ℕ) : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
    have h_two := tendsto_rpow_inv_nat_const (a := 2) (by norm_num)
    exact h_two.comp (Filter.tendsto_add_atTop_nat 3)
  have h_rhs_tendsto : Filter.Tendsto
      (fun k : ℕ => Real.sqrt ((2 : ℝ) ^ (((k + 3 : ℕ) : ℝ)⁻¹)) * Real.sqrt (y k))
      Filter.atTop (nhds (Real.sqrt 1 * Real.sqrt L)) :=
    ((Real.continuous_sqrt.tendsto 1).comp h_two_shift).mul
      ((Real.continuous_sqrt.tendsto L).comp hL_tendsto)
  rw [Real.sqrt_one, one_mul] at h_rhs_tendsto
  have h_sub_eq : (fun k : ℕ => y (2 * k + 3)) =
      (fun k : ℕ => Real.sqrt ((2 : ℝ) ^ (((k + 3 : ℕ) : ℝ)⁻¹)) * Real.sqrt (y k)) :=
    funext h_eq_prod
  rw [h_sub_eq] at h_sub
  have hL_eq_sqrt : L = Real.sqrt L := tendsto_nhds_unique h_sub h_rhs_tendsto
  have hL_eq_one : L = 1 := eq_one_of_eq_sqrt hL_ge_one hL_eq_sqrt
  rw [hL_eq_one] at hL_tendsto
  -- Shift index back from `k + 3` to `n`
  have h_shift : Filter.Tendsto (fun n : ℕ => y (n - 3)) Filter.atTop (nhds 1) := by
    refine hL_tendsto.comp ?_
    refine Filter.tendsto_atTop_atTop.mpr fun N => ⟨N + 3, fun n hn => by omega⟩
  refine h_shift.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn
  dsimp only [y]
  rw [show n - 3 + 3 = n by omega]

-- Zone 6: Non-Vacuity Witness

/-- Non-vacuity witness: `lim_{n→∞} 2^(1/n) = 1`. -/
theorem tendsto_two_rpow_inv_nat :
    Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) :=
  tendsto_rpow_inv_nat_const (by norm_num)

-- Zone 7: Axiom Audit

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.tendsto_rpow_inv_nat_const' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_rpow_inv_nat_const

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.tendsto_nat_rpow_inv_nat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tendsto_nat_rpow_inv_nat

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
