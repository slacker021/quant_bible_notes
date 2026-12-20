import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

/-!
# Abel's Lemma for Power Series

Backlink: [[Proof of Abel's Lemma for Power Series]]

## Structure (7 zones)
1. Imports & docstring
2. Term bound helper
3. Proposition 1: Absolute convergence & geometric tail bound for `‖z‖ < ‖z₀*‖`
4. Proposition 2: Uniform convergence on `Metric.closedBall 0 R₀` for `0 ≤ R₀ < ‖z₀*‖`
5. Proposition 2 (cont.): Divergence outside `‖z‖ > ‖z₁‖` & combined main theorem
6. Non-vacuity witness (geometric series `c n = 1`, `z₀* = 1`, `M = 1`)
7. Sensitivity counterexample (boundary `‖z‖ = ‖z₀*‖` does not guarantee convergence)
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.AbelsLemmaPowerSeries

/-! ## Zone 2: Term bound helper -/

/-- Factorized norm bound for terms of a power series when `‖c n * z₀ ^ n‖ ≤ M`. -/
lemma term_norm_le
    {c : ℕ → ℂ} {z₀ z : ℂ} {M : ℝ}
    (hz₀ : z₀ ≠ 0)
    (hb : ∀ n : ℕ, ‖c n * z₀ ^ n‖ ≤ M)
    (n : ℕ) :
    ‖c n * z ^ n‖ ≤ M * (‖z‖ / ‖z₀‖) ^ n := by
  have hfact : c n * z ^ n = (c n * z₀ ^ n) * (z / z₀) ^ n := by
    rw [div_pow, mul_assoc, mul_div_cancel₀ _ (pow_ne_zero n hz₀)]
  rw [hfact, norm_mul, norm_pow, norm_div]
  exact mul_le_mul_of_nonneg_right (hb n)
    (pow_nonneg (div_nonneg (norm_nonneg z) (norm_nonneg z₀)) n)

/-! ## Zone 3: Proposition 1 — Absolute convergence inside the open disk -/

/-- **Proposition 1 (Abel's Lemma, Absolute Convergence):**
If `‖c n * z₀ ^ n‖ ≤ M` for all `n` with `z₀ ≠ 0` and `0 < M`, then for every `z : ℂ`
with `‖z‖ < ‖z₀‖`, the series `∑ c n * z ^ n` converges absolutely (hence converges in `ℂ`)
and satisfies `∑' n, ‖c n * z ^ n‖ ≤ M / (1 - ‖z‖ / ‖z₀‖)`. -/
theorem prop1_abs_converges
    {c : ℕ → ℂ} {z₀ z : ℂ} {M : ℝ}
    (hz₀ : z₀ ≠ 0)
    (hM : 0 < M)
    (hb : ∀ n : ℕ, ‖c n * z₀ ^ n‖ ≤ M)
    (hz : ‖z‖ < ‖z₀‖) :
    Summable (fun n => ‖c n * z ^ n‖) ∧
    Summable (fun n => c n * z ^ n) ∧
    (∑' n, ‖c n * z ^ n‖) ≤ M / (1 - ‖z‖ / ‖z₀‖) := by
  set r : ℝ := ‖z‖ / ‖z₀‖ with hr_def
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg z) hz₀_pos.le
  have hr_lt_one : r < 1 := (div_lt_one hz₀_pos).mpr hz
  have hgeom : HasSum (fun n : ℕ => M * r ^ n) (M / (1 - r)) := by
    have h := (hasSum_geometric_of_lt_one hr_nonneg hr_lt_one).mul_left M
    simpa [div_eq_mul_inv] using h
  have hterm : ∀ n : ℕ, ‖c n * z ^ n‖ ≤ M * r ^ n :=
    term_norm_le hz₀ hb
  have hsum_norm : Summable (fun n => ‖c n * z ^ n‖) :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hterm hgeom.summable
  have hsum : Summable (fun n => c n * z ^ n) :=
    hsum_norm.of_norm
  have hle : (∑' n, ‖c n * z ^ n‖) ≤ M / (1 - r) := by
    rw [← hgeom.tsum_eq]
    exact hsum_norm.tsum_le_tsum hterm hgeom.summable
  exact ⟨hsum_norm, hsum, hle⟩

/-! ## Zone 4: Proposition 2 (part 1) — Uniform convergence on closed subdisks -/

/-- **Proposition 2 (Uniform Convergence on Closed Subdisks):**
Under the hypotheses of Proposition 1, for any `R₀` with `0 ≤ R₀ < ‖z₀‖`, the power series
`∑ c n * z ^ n` converges uniformly on `Metric.closedBall (0 : ℂ) R₀`. -/
theorem prop2_uniform_converges
    {c : ℕ → ℂ} {z₀ : ℂ} {M R₀ : ℝ}
    (hz₀ : z₀ ≠ 0)
    (hR₀_nonneg : 0 ≤ R₀)
    (hR₀_lt : R₀ < ‖z₀‖)
    (hb : ∀ n : ℕ, ‖c n * z₀ ^ n‖ ≤ M) :
    TendstoUniformlyOn
      (fun (s : Finset ℕ) (z : ℂ) => ∑ n ∈ s, c n * z ^ n)
      (fun z : ℂ => ∑' n, c n * z ^ n)
      Filter.atTop
      (Metric.closedBall (0 : ℂ) R₀) := by
  set ρ : ℝ := R₀ / ‖z₀‖ with hρ_def
  have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
  have hρ_nonneg : 0 ≤ ρ := div_nonneg hR₀_nonneg hz₀_pos.le
  have hρ_lt_one : ρ < 1 := (div_lt_one hz₀_pos).mpr hR₀_lt
  have hM_sum : Summable (fun n : ℕ => M * ρ ^ n) :=
    (summable_geometric_of_lt_one hρ_nonneg hρ_lt_one).mul_left M
  have hbound : ∀ n : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) R₀, ‖c n * z ^ n‖ ≤ M * ρ ^ n := by
    intro n z hz
    have hzn : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg _) (hb 0)
    calc ‖c n * z ^ n‖
        ≤ M * (‖z‖ / ‖z₀‖) ^ n := term_norm_le hz₀ hb n
      _ ≤ M * (R₀ / ‖z₀‖) ^ n := by
          apply mul_le_mul_of_nonneg_left _ hM_nonneg
          exact pow_le_pow_left₀ (div_nonneg (norm_nonneg z) hz₀_pos.le)
            (div_le_div_of_nonneg_right hzn hz₀_pos.le) n
  exact tendstoUniformlyOn_tsum hM_sum hbound

/-! ## Zone 5: Proposition 2 (part 2) — Divergence outside & combined theorem -/

/-- **Proposition 2 (Exterior Divergence):**
If `∑ c n * z₁ ^ n` diverges, then `∑ c n * z ^ n` diverges for every `z : ℂ` with `‖z₁‖ < ‖z‖`. -/
theorem prop2_diverges_outside
    {c : ℕ → ℂ} {z₁ z : ℂ}
    (hdiv : ¬ Summable (fun n => c n * z₁ ^ n))
    (hz : ‖z₁‖ < ‖z‖) :
    ¬ Summable (fun n => c n * z ^ n) := by
  intro hsum
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    exact not_lt_of_ge (norm_nonneg z₁) hz
  have hzero : Filter.Tendsto (fun n => c n * z ^ n) Filter.atTop (nhds 0) :=
    hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hzero) 1 zero_lt_one
  set M : ℝ := max (1 : ℝ) ((Finset.range (N + 1)).sup'
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun n => ‖c n * z ^ n‖))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hb : ∀ n : ℕ, ‖c n * z ^ n‖ ≤ M := by
    intro n
    by_cases hn : n < N + 1
    · exact le_trans (Finset.le_sup' (fun k => ‖c k * z ^ k‖) (Finset.mem_range.mpr hn))
        (le_max_right _ _)
    · have h1 : ‖c n * z ^ n‖ < 1 := by
        simpa [dist_zero_right] using hN n (by omega)
      exact le_trans h1.le (le_max_left _ _)
  exact hdiv (prop1_abs_converges hz_ne hM_pos hb hz).2.1

/-- **Abel's Lemma for Power Series (Combined Statement):** -/
theorem abels_lemma_power_series
    {c : ℕ → ℂ} {z₀ : ℂ} {M : ℝ}
    (hz₀ : z₀ ≠ 0)
    (hM : 0 < M)
    (hb : ∀ n : ℕ, ‖c n * z₀ ^ n‖ ≤ M) :
    (∀ z : ℂ, ‖z‖ < ‖z₀‖ →
      Summable (fun n => ‖c n * z ^ n‖) ∧
      Summable (fun n => c n * z ^ n) ∧
      (∑' n, ‖c n * z ^ n‖) ≤ M / (1 - ‖z‖ / ‖z₀‖)) ∧
    (∀ R₀ : ℝ, 0 ≤ R₀ → R₀ < ‖z₀‖ →
      TendstoUniformlyOn
        (fun (s : Finset ℕ) (z : ℂ) => ∑ n ∈ s, c n * z ^ n)
        (fun z : ℂ => ∑' n, c n * z ^ n)
        Filter.atTop
        (Metric.closedBall (0 : ℂ) R₀)) ∧
    (∀ z₁ z : ℂ, ¬ Summable (fun n => c n * z₁ ^ n) → ‖z₁‖ < ‖z‖ →
      ¬ Summable (fun n => c n * z ^ n)) :=
  ⟨fun _ hz => prop1_abs_converges hz₀ hM hb hz,
   fun _ hR₀ hlt => prop2_uniform_converges hz₀ hR₀ hlt hb,
   fun _ _ hdiv hz => prop2_diverges_outside hdiv hz⟩

/-! ## Zone 6: Non-vacuity witness -/

/-- Concrete witness: `c n = 1`, `z₀ = 1`, `M = 1`, `z = 1/2`. -/
example :
    Summable (fun n : ℕ => ‖(1 : ℂ) * ((1 / 2 : ℂ)) ^ n‖) ∧
    Summable (fun n : ℕ => (1 : ℂ) * ((1 / 2 : ℂ)) ^ n) ∧
    (∑' n : ℕ, ‖(1 : ℂ) * ((1 / 2 : ℂ)) ^ n‖) ≤ 1 / (1 - ‖(1 / 2 : ℂ)‖ / ‖(1 : ℂ)‖) := by
  apply prop1_abs_converges (z₀ := 1) (M := 1)
  · norm_num
  · norm_num
  · intro n; simp
  · norm_num

/-! ## Zone 7: Sensitivity counterexample -/

/-- At the boundary `‖z‖ = ‖z₀‖` (with `c n = 1`, `z₀ = 1`, `M = 1`, `z = 1`),
the boundedness hypothesis holds, yet the power series does NOT converge. -/
theorem boundary_not_summable :
    (∀ n : ℕ, ‖(1 : ℂ) * (1 : ℂ) ^ n‖ ≤ 1) ∧
    ¬ Summable (fun n : ℕ => (1 : ℂ) * (1 : ℂ) ^ n) := by
  constructor
  · intro n; simp
  · intro hsum
    have h0 : Filter.Tendsto (fun _ : ℕ => (1 : ℂ)) Filter.atTop (nhds 0) := by
      simpa using hsum.tendsto_atTop_zero
    have h1 : (1 : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0
    norm_num at h1

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.AbelsLemmaPowerSeries
