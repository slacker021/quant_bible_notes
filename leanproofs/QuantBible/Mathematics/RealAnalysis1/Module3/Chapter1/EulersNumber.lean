-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BinomialTheorem
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.WeierstrassMonotoneConvergence

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Theorem and Definition: Euler's Number (e)
# Markdown Proof: [[Derivation of Euler's Number e]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: The sequence `{x_n}_{n=1}^∞` with `x_n = (1 + 1/n)^n` is
  indexed by `n : ℕ` via `eulerSeq n := (1 + 1 / (n + 1))^ (n + 1)` to avoid the `n = 0`
  division-by-zero edge case in `ℕ → ℝ`. Every theorem premise mirrors the Markdown proof.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Definitions and Auxiliary Lemmas

/--
The sequence defining Euler's number:
`eulerSeq n = (1 + 1 / (n + 1)) ^ (n + 1)`, corresponding to `x_{n+1}` for `n ≥ 0`.
-/
noncomputable def eulerSeq (n : ℕ) : ℝ :=
  (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1)

/--
The `k`-th term in the binomial expansion of `(1 + 1/m)^m`:
`eulerTerm m k = (1 / k!) * ∏_{j=0}^{k-1} (1 - j / m)`.
-/
noncomputable def eulerTerm (m k : ℕ) : ℝ :=
  (1 / (Nat.factorial k : ℝ)) * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (m : ℝ))

/--
Rewrites the `k`-th binomial summand `(choose m k) * (1/m)^k` as `eulerTerm m k`
for `m ≥ 1` and `k ≤ m`.
-/
lemma choose_mul_inv_pow_eq_eulerTerm {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m) :
    (Nat.choose m k : ℝ) * (1 / (m : ℝ)) ^ k = eulerTerm m k := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
  have hk_fact_pos : (0 : ℝ) < (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hk_fact_ne : (Nat.factorial k : ℝ) ≠ 0 := ne_of_gt hk_fact_pos
  have h_desc_nat : Nat.factorial k * Nat.choose m k = m.descFactorial k :=
    (Nat.descFactorial_eq_factorial_mul_choose m k).symm
  have h_desc_real : (Nat.choose m k : ℝ) = (m.descFactorial k : ℝ) / (Nat.factorial k : ℝ) := by
    have h_cast : (Nat.factorial k : ℝ) * (Nat.choose m k : ℝ) = (m.descFactorial k : ℝ) := by
      exact_mod_cast h_desc_nat
    field_simp [hk_fact_ne]
    linarith
  have h_desc_prod : ∀ r : ℕ, m.descFactorial r = ∏ j ∈ Finset.range r, (m - j) := by
    intro r
    induction r with
    | zero => simp
    | succ s ih =>
      rw [Nat.descFactorial_succ, ih, Finset.prod_range_succ, mul_comm]
  have h_prod :
      (m.descFactorial k : ℝ) * (1 / (m : ℝ)) ^ k =
        ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (m : ℝ)) := by
    rw [h_desc_prod k, Nat.cast_prod]
    rw [show (1 / (m : ℝ)) ^ k = ∏ _j ∈ Finset.range k, (1 / (m : ℝ)) by
      rw [Finset.prod_const, Finset.card_range]]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hj_le : j ≤ m := le_of_lt (lt_of_lt_of_le hj_lt hkm)
    rw [Nat.cast_sub hj_le]
    field_simp [hm_ne]
  rw [eulerTerm, h_desc_real]
  calc
    (m.descFactorial k : ℝ) / (Nat.factorial k : ℝ) * (1 / (m : ℝ)) ^ k
      = (1 / (Nat.factorial k : ℝ)) * ((m.descFactorial k : ℝ) * (1 / (m : ℝ)) ^ k) := by ring
    _ = (1 / (Nat.factorial k : ℝ)) * ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (m : ℝ)) := by
          rw [h_prod]

/--
Binomial expansion of `(1 + 1/m)^m` using `binomial_theorem` and `eulerTerm`.
-/
lemma one_add_inv_pow_eq_sum_eulerTerm {m : ℕ} (hm : 1 ≤ m) :
    (1 + 1 / (m : ℝ)) ^ m = ∑ k ∈ Finset.range (m + 1), eulerTerm m k := by
  rw [binomial_theorem 1 (1 / (m : ℝ)) m]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  simp only [one_pow, mul_one]
  exact choose_mul_inv_pow_eq_eulerTerm hm hkm

/--
Each term `eulerTerm m k` is nondecreasing in `m` for `1 ≤ m` and `k ≤ m`.
-/
lemma eulerTerm_le_succ {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m) :
    eulerTerm m k ≤ eulerTerm (m + 1) k := by
  unfold eulerTerm
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h_prod_le : ∀ r : ℕ, r ≤ m →
      ∏ j ∈ Finset.range r, (1 - (j : ℝ) / (m : ℝ)) ≤
        ∏ j ∈ Finset.range r, (1 - (j : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ s ih =>
      intro hs
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      have hs_le : s ≤ m := by omega
      have h_ih := ih hs_le
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
      have h_div_le_one : (s : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hs_le)
      have h_fac_nn : 0 ≤ 1 - (s : ℝ) / (m : ℝ) := by linarith
      have h_div_cmp : (s : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ (s : ℝ) / (m : ℝ) := by
        push_cast
        exact div_le_div_of_nonneg_left (by positivity) hm_pos (by linarith)
      have h_fac_le : 1 - (s : ℝ) / (m : ℝ) ≤ 1 - (s : ℝ) / ((m + 1 : ℕ) : ℝ) := by linarith
      have h_prod_nn : ∀ t : ℕ, t ≤ m + 1 → 0 ≤ ∏ j ∈ Finset.range t, (1 - (j : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
        intro t
        induction t with
        | zero => intro _; simp
        | succ u ihu =>
          intro hu
          rw [Finset.prod_range_succ]
          have hu_le : (u : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show u ≤ m + 1 by omega)
          have h_pos1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos m)
          have h_d : (u : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one h_pos1).mpr hu_le
          exact mul_nonneg (ihu (by omega)) (by linarith)
      exact mul_le_mul h_ih h_fac_le h_fac_nn (h_prod_nn s (by omega))
  exact h_prod_le k hkm

/--
Every term `eulerTerm m k` with `k ≤ m` and `1 ≤ m` is strictly positive.
-/
lemma eulerTerm_pos {m k : ℕ} (hm : 1 ≤ m) (hkm : k ≤ m) :
    0 < eulerTerm m k := by
  unfold eulerTerm
  refine mul_pos (by positivity) ?_
  induction k with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ]
    have hr_lt_m : (r : ℝ) < (m : ℝ) := by exact_mod_cast (show r < m by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
    have h_div : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).mpr hr_lt_m
    exact mul_pos (ih (by omega)) (by linarith)

/--
Factorial lower bound: `2 ^ (k - 1) ≤ k!` for all `k ≥ 1`.
-/
lemma two_pow_pred_le_factorial : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) ≤ Nat.factorial k
  | 0, hk => absurd hk (by omega)
  | 1, _ => by norm_num
  | k + 2, _ => by
    have ih := two_pow_pred_le_factorial (k + 1) (by omega)
    calc
      2 ^ (k + 2 - 1) = 2 * 2 ^ (k + 1 - 1) := by
        rw [show k + 2 - 1 = (k + 1 - 1) + 1 by omega, pow_succ]
        ring
      _ ≤ (k + 2) * Nat.factorial (k + 1) := Nat.mul_le_mul (by omega) ih
      _ = Nat.factorial (k + 2) := (Nat.factorial_succ (k + 1)).symm

/--
Finite geometric sum bound: `∑_{j=0}^{m-1} (1/2)^j < 2` for all `m : ℕ`.
-/
lemma geom_half_sum_lt_two (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j) < 2 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have h_eq : ∑ j ∈ Finset.range (k + 1), ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ (k + 1) := by
      clear ih
      induction k with
      | zero => norm_num
      | succ r ihr =>
        rw [Finset.sum_range_succ, ihr]
        ring
    rw [h_eq]
    have h_pos : (0 : ℝ) < 2 * (1 / 2 : ℝ) ^ (k + 1) := by positivity
    linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
The sequence `eulerSeq n = (1 + 1 / (n + 1)) ^ (n + 1)` is strictly increasing.
-/
theorem eulerSeq_strictMono : StrictMono eulerSeq := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  let m := n + 1
  have hm : 1 ≤ m := by omega
  have h_lhs : eulerSeq n = ∑ k ∈ Finset.range (m + 1), eulerTerm m k := by
    change (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) = _
    have h_cast : ((n : ℝ) + 1) = (m : ℝ) := by push_cast [m]; ring
    rw [h_cast]
    exact one_add_inv_pow_eq_sum_eulerTerm hm
  have h_rhs : eulerSeq (n + 1) = ∑ k ∈ Finset.range (m + 2), eulerTerm (m + 1) k := by
    change (1 + 1 / (((n + 1 : ℕ) : ℝ) + 1)) ^ (n + 1 + 1) = _
    have h_cast : (((n + 1 : ℕ) : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast [m]; ring
    rw [h_cast]
    exact one_add_inv_pow_eq_sum_eulerTerm (by omega)
  rw [h_lhs, h_rhs, Finset.sum_range_succ (eulerTerm (m + 1)) (m + 1)]
  have h_sum_le :
      ∑ k ∈ Finset.range (m + 1), eulerTerm m k ≤
        ∑ k ∈ Finset.range (m + 1), eulerTerm (m + 1) k := by
    refine Finset.sum_le_sum fun k hk => ?_
    exact eulerTerm_le_succ hm (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  have h_last_pos : 0 < eulerTerm (m + 1) (m + 1) :=
    eulerTerm_pos (by omega) (le_refl _)
  linarith

/--
Every term of `eulerSeq` is strictly bounded above by `3`.
-/
theorem eulerSeq_lt_three (n : ℕ) : eulerSeq n < 3 := by
  let m := n + 1
  have hm : 1 ≤ m := by omega
  have h_exp : eulerSeq n = ∑ k ∈ Finset.range (m + 1), eulerTerm m k := by
    change (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) = _
    have h_cast : ((n : ℝ) + 1) = (m : ℝ) := by push_cast [m]; ring
    rw [h_cast]
    exact one_add_inv_pow_eq_sum_eulerTerm hm
  rw [h_exp, Finset.sum_range_succ']
  have h_zero : eulerTerm m 0 = 1 := by
    simp [eulerTerm]
  rw [h_zero]
  have h_tail_le :
      ∑ j ∈ Finset.range m, eulerTerm m (j + 1) ≤
        ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j) := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_lt : j < m := Finset.mem_range.mp hj
    have h_prod_le :
        ∏ i ∈ Finset.range (j + 1), (1 - (i : ℝ) / (m : ℝ)) ≤ 1 := by
      have h_aux : ∀ r : ℕ, r ≤ m → ∏ i ∈ Finset.range r, (1 - (i : ℝ) / (m : ℝ)) ≤ 1 := by
        intro r hr
        induction r with
        | zero => simp
        | succ s ihs =>
          rw [Finset.prod_range_succ]
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
          have h_d_le : (s : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (show s ≤ m by omega))
          have h_d_nn : (0 : ℝ) ≤ (s : ℝ) / (m : ℝ) := by positivity
          have h_fac_le : 1 - (s : ℝ) / (m : ℝ) ≤ 1 := by linarith
          have h_fac_nn : 0 ≤ 1 - (s : ℝ) / (m : ℝ) := by linarith
          calc
            (∏ i ∈ Finset.range s, (1 - (i : ℝ) / (m : ℝ))) * (1 - (s : ℝ) / (m : ℝ))
              ≤ 1 * (1 - (s : ℝ) / (m : ℝ)) :=
                mul_le_mul_of_nonneg_right (ihs (by omega)) h_fac_nn
            _ = 1 - (s : ℝ) / (m : ℝ) := one_mul _
            _ ≤ 1 := h_fac_le
      exact h_aux (j + 1) (by omega)
    have h_fact_le : (2 : ℝ) ^ j ≤ (Nat.factorial (j + 1) : ℝ) := by
      exact_mod_cast two_pow_pred_le_factorial (j + 1) (by omega)
    have h_inv_le : 1 / (Nat.factorial (j + 1) : ℝ) ≤ (1 / 2 : ℝ) ^ j := by
      have h_pow_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
      calc
        1 / (Nat.factorial (j + 1) : ℝ) ≤ 1 / (2 : ℝ) ^ j :=
          one_div_le_one_div_of_le h_pow_pos h_fact_le
        _ = (1 / 2 : ℝ) ^ j := by rw [one_div_pow]
    unfold eulerTerm
    calc
      1 / (Nat.factorial (j + 1) : ℝ) * ∏ i ∈ Finset.range (j + 1), (1 - (i : ℝ) / (m : ℝ))
        ≤ 1 / (Nat.factorial (j + 1) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left h_prod_le (by positivity)
      _ = 1 / (Nat.factorial (j + 1) : ℝ) := mul_one _
      _ ≤ (1 / 2 : ℝ) ^ j := h_inv_le
  have h_geom : ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j) < 2 := geom_half_sum_lt_two m
  linarith

/--
The range of `eulerSeq` is bounded above (by `3`).
-/
theorem eulerSeq_bddAbove : BddAbove (Set.range eulerSeq) := by
  refine ⟨3, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact le_of_lt (eulerSeq_lt_three n)

/--
Every term of `eulerSeq` is at least `2`.
-/
theorem two_le_eulerSeq (n : ℕ) : 2 ≤ eulerSeq n := by
  have h0 : eulerSeq 0 = 2 := by
    simp [eulerSeq]
    norm_num
  have h_le : eulerSeq 0 ≤ eulerSeq n := eulerSeq_strictMono.monotone (Nat.zero_le n)
  linarith

/--
Definition of Euler's number `e` as the supremum (limit) of `eulerSeq`.
-/
noncomputable def eulersNumber : ℝ :=
  sSup (Set.range eulerSeq)

/--
Euler's Number Convergence Theorem:
The strictly increasing sequence `eulerSeq n = (1 + 1 / (n + 1)) ^ (n + 1)` converges
to `eulersNumber` as `n → ∞`, and `2 < eulersNumber ≤ 3`.
-/
theorem eulersNumber_tendsto_and_bounds :
    Filter.Tendsto eulerSeq Filter.atTop (nhds eulersNumber) ∧
      2 < eulersNumber ∧ eulersNumber ≤ 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact weierstrass_monotone_nondecreasing_tendsto_sSup
      eulerSeq eulerSeq_strictMono.monotone eulerSeq_bddAbove
  · have h0 : eulerSeq 0 = 2 := by
      simp [eulerSeq]
      norm_num
    have h01 : eulerSeq 0 < eulerSeq 1 := eulerSeq_strictMono (by omega)
    have h1_le : eulerSeq 1 ≤ eulersNumber :=
      le_csSup eulerSeq_bddAbove ⟨1, rfl⟩
    linarith
  · exact csSup_le (Set.range_nonempty eulerSeq) fun _ ⟨n, hn⟩ => by
      rw [← hn]
      exact le_of_lt (eulerSeq_lt_three n)

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.eulerSeq_strictMono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eulerSeq_strictMono

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.eulerSeq_lt_three' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eulerSeq_lt_three

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.eulersNumber_tendsto_and_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eulersNumber_tendsto_and_bounds

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
