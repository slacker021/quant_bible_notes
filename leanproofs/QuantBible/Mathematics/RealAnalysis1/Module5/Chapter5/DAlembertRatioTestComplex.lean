import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Basic

/-!
# D'Alembert Ratio Test for Complex Series

Formalization of `[[Proof of D'Alembert Ratio Test for Complex Series]]`.

- **Absolute Convergence ($\ell < 1$)**: If $a_n \in \mathbb{C} \setminus \{0\}$ and
  $\|a_{n+1} / a_n\| \to \ell < 1$, then $\sum \|a_n\|$ converges and hence $\sum a_n$
  converges in $\mathbb{C}$.
- **Divergence ($\ell > 1$)**: If $a_n \in \mathbb{C} \setminus \{0\}$ and
  $\|a_{n+1} / a_n\| \to \ell > 1$, then $\|a_n\|$ does not tend to $0$, so $\sum a_n$
  diverges.
-/

open Filter Topology

namespace RealAnalysis1.Module5.Chapter5

/-! ### Zone 1: Definitions -/

/-- The ratio sequence $\|a_{n+1} / a_n\|$ associated to a complex sequence $a$. -/
noncomputable def termRatioNorm (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  ‖a (n + 1) / a n‖

/-! ### Zone 2: Auxiliary Lemmas -/

/-- Inductive geometric upper bound: if $\|a_{n+1}\| \le q \|a_n\|$ for all $n \ge N$,
then $\|a_{N+k}\| \le q^k \|a_N\|$ for all $k \in \mathbb{N}$. -/
lemma norm_le_pow_mul_of_step {a : ℕ → ℂ} {q : ℝ} {N : ℕ}
    (hq : 0 ≤ q) (hstep : ∀ n ≥ N, ‖a (n + 1)‖ ≤ q * ‖a n‖) (k : ℕ) :
    ‖a (N + k)‖ ≤ q ^ k * ‖a N‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep (N + k) (Nat.le_add_right N k)
    calc
      ‖a (N + (k + 1))‖ = ‖a (N + k + 1)‖ := by rw [Nat.add_assoc]
      _ ≤ q * ‖a (N + k)‖ := h
      _ ≤ q * (q ^ k * ‖a N‖) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (k + 1) * ‖a N‖ := by ring

/-- Inductive geometric lower bound: if $q \|a_n\| \le \|a_{n+1}\|$ for all $n \ge N$,
then $q^k \|a_N\| \le \|a_{N+k}\|$ for all $k \in \mathbb{N}$. -/
lemma pow_mul_le_norm_of_step {a : ℕ → ℂ} {q : ℝ} {N : ℕ}
    (hq : 0 ≤ q) (hstep : ∀ n ≥ N, q * ‖a n‖ ≤ ‖a (n + 1)‖) (k : ℕ) :
    q ^ k * ‖a N‖ ≤ ‖a (N + k)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hstep (N + k) (Nat.le_add_right N k)
    calc
      q ^ (k + 1) * ‖a N‖ = q * (q ^ k * ‖a N‖) := by ring
      _ ≤ q * ‖a (N + k)‖ := mul_le_mul_of_nonneg_left ih hq
      _ ≤ ‖a (N + k + 1)‖ := h
      _ = ‖a (N + (k + 1))‖ := by rw [Nat.add_assoc]

/-! ### Zone 3: Main Theorems -/

/-- **D'Alembert Ratio Test (Absolute Convergence)**: If $a_n \neq 0$ for all $n$ and
$\|a_{n+1} / a_n\| \to \ell < 1$, then $\sum_{n=0}^{\infty} \|a_n\|$ is summable. -/
theorem ratio_test_abs_summable {a : ℕ → ℂ} {ℓ : ℝ}
    (ha : ∀ n, a n ≠ 0)
    (hlim : Tendsto (termRatioNorm a) atTop (nhds ℓ))
    (hℓ : ℓ < 1) :
    Summable (fun n : ℕ => ‖a n‖) := by
  obtain ⟨q, hℓq, hq1⟩ := exists_between hℓ
  have hℓ_nonneg : 0 ≤ ℓ := by
    refine ge_of_tendsto' hlim fun n => norm_nonneg _
  have hq_nonneg : 0 ≤ q := le_trans hℓ_nonneg (le_of_lt hℓq)
  have hev : ∀ᶠ n in atTop, termRatioNorm a n < q :=
    hlim.eventually (gt_mem_nhds hℓq)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hstep : ∀ n ≥ N, ‖a (n + 1)‖ ≤ q * ‖a n‖ := fun n hn => by
    have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr (ha n)
    have hrat : ‖a (n + 1)‖ / ‖a n‖ < q := by
      simpa [termRatioNorm, norm_div] using hN n hn
    exact le_of_lt ((div_lt_iff₀ hpos).mp hrat)
  have htail_geom : Summable (fun k : ℕ => q ^ k * ‖a N‖) :=
    (summable_geometric_of_lt_one hq_nonneg hq1).mul_right ‖a N‖
  have htail : Summable (fun k : ℕ => ‖a (k + N)‖) := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) htail_geom
    simpa [Nat.add_comm] using norm_le_pow_mul_of_step hq_nonneg hstep k
  exact (summable_nat_add_iff N).mp htail

/-- **D'Alembert Ratio Test (Convergence in $\mathbb{C}$)**: Under the same hypotheses
as `ratio_test_abs_summable`, $\sum_{n=0}^{\infty} a_n$ converges in $\mathbb{C}$. -/
theorem ratio_test_summable {a : ℕ → ℂ} {ℓ : ℝ}
    (ha : ∀ n, a n ≠ 0)
    (hlim : Tendsto (termRatioNorm a) atTop (nhds ℓ))
    (hℓ : ℓ < 1) :
    Summable a :=
  Summable.of_norm (ratio_test_abs_summable ha hlim hℓ)

/-- **D'Alembert Ratio Test (Divergence)**: If $a_n \neq 0$ for all $n$ and
$\|a_{n+1} / a_n\| \to \ell > 1$, then $\sum_{n=0}^{\infty} a_n$ does not converge. -/
theorem ratio_test_not_summable {a : ℕ → ℂ} {ℓ : ℝ}
    (ha : ∀ n, a n ≠ 0)
    (hlim : Tendsto (termRatioNorm a) atTop (nhds ℓ))
    (hℓ : 1 < ℓ) :
    ¬ Summable a := by
  intro hsum
  obtain ⟨q, h1q, hqℓ⟩ := exists_between hℓ
  have hq_nonneg : 0 ≤ q := le_of_lt (lt_trans zero_lt_one h1q)
  have hev : ∀ᶠ n in atTop, q < termRatioNorm a n :=
    hlim.eventually (lt_mem_nhds hqℓ)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hstep : ∀ n ≥ N, q * ‖a n‖ ≤ ‖a (n + 1)‖ := fun n hn => by
    have hpos : 0 < ‖a n‖ := norm_pos_iff.mpr (ha n)
    have hrat : q < ‖a (n + 1)‖ / ‖a n‖ := by
      simpa [termRatioNorm, norm_div] using hN n hn
    exact le_of_lt ((lt_div_iff₀ hpos).mp hrat)
  have htend0 : Tendsto (fun n : ℕ => ‖a n‖) atTop (nhds 0) := by
    simpa [norm_zero] using hsum.tendsto_atTop_zero.norm
  have hposN : 0 < ‖a N‖ := norm_pos_iff.mpr (ha N)
  have hev_lt : ∀ᶠ n in atTop, ‖a n‖ < ‖a N‖ :=
    htend0.eventually (gt_mem_nhds hposN)
  rw [Filter.eventually_atTop] at hev_lt
  obtain ⟨M, hM⟩ := hev_lt
  let k := M
  have hlow : ‖a N‖ ≤ ‖a (N + k)‖ := by
    have h1 : (1 : ℝ) ≤ q ^ k := one_le_pow₀ (le_of_lt h1q)
    calc
      ‖a N‖ = 1 * ‖a N‖ := (one_mul _).symm
      _ ≤ q ^ k * ‖a N‖ := mul_le_mul_of_nonneg_right h1 (le_of_lt hposN)
      _ ≤ ‖a (N + k)‖ := pow_mul_le_norm_of_step hq_nonneg hstep k
  have hlt : ‖a (N + k)‖ < ‖a N‖ := hM (N + k) (Nat.le_add_left M N)
  exact not_lt_of_ge hlow hlt

/-! ### Zone 4: Non-Vacuity Witness -/

/-- Non-vacuity witness: the geometric series $a_n = (1/2)^n$ has non-zero terms,
ratio norm identically $1/2 < 1$, and is summable by `ratio_test_summable`. -/
theorem dalembert_nonvacuity_witness :
    Summable (fun n : ℕ => (1 / 2 : ℂ) ^ n) := by
  refine ratio_test_summable (ℓ := (1 / 2 : ℝ)) ?_ ?_ (by norm_num)
  · intro n
    exact pow_ne_zero n (by norm_num)
  · have hconst : termRatioNorm (fun n : ℕ => (1 / 2 : ℂ) ^ n) = fun _ => (1 / 2 : ℝ) := by
      funext n
      unfold termRatioNorm
      have hdiv : (1 / 2 : ℂ) ^ (n + 1) / (1 / 2 : ℂ) ^ n = (1 / 2 : ℂ) := by
        rw [pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero n (by norm_num))]
      rw [hdiv]
      norm_num
    rw [hconst]
    exact tendsto_const_nhds

end RealAnalysis1.Module5.Chapter5
