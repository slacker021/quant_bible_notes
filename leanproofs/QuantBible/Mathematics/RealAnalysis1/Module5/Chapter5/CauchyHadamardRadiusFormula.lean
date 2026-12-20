import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.ENNReal.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Cauchy-Hadamard Radius Formula and Convergence Disk

Backlink: [[Proof of Cauchy-Hadamard Radius Formula and Convergence Disk]]

## Structure (7 zones)
1. Imports & docstring
2. Definitions: `limsupRoot` and `radius` in `ℝ≥0∞`
3. Interior absolute convergence: `(‖z‖₊ : ENNReal) < radius c → Summable`
4. Uniform convergence on closed subdisks `Metric.closedBall 0 R₀`
5. Exterior divergence & combined main theorem `cauchy_hadamard_radius_formula`
6. Non-vacuity witness (geometric series `c n = 1`, `R = 1`)
7. Sensitivity counterexample (boundary `‖z‖ = R` does not guarantee convergence)
-/

open Filter Topology NNReal ENNReal

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardRadiusFormula

/-! ## Zone 2: Definitions -/

/-- The Cauchy-Hadamard limsup `L = limsup_{n → ∞} ‖c n‖^{1/n}` in `ℝ≥0∞`. -/
noncomputable def limsupRoot (c : ℕ → ℂ) : ENNReal :=
  limsup (fun n : ℕ => (‖c n‖₊ : ENNReal) ^ (1 / (n : ℝ))) atTop

/-- The radius of convergence `R = L⁻¹` in `ℝ≥0∞`, with `0⁻¹ = ⊤` and `⊤⁻¹ = 0`. -/
noncomputable def radius (c : ℕ → ℂ) : ENNReal :=
  (limsupRoot c)⁻¹

/-- Convert `(‖z‖₊ : ENNReal) < (limsupRoot c)⁻¹` into `limsupRoot c * ‖z‖₊ < 1`. -/
lemma limsupRoot_mul_lt_one {c : ℕ → ℂ} {r : ℝ≥0} (hr : (r : ENNReal) < radius c) :
    limsupRoot c * (r : ENNReal) < 1 := by
  by_cases hL : limsupRoot c = 0
  · simp [hL]
  · by_cases hLtop : limsupRoot c = ⊤
    · simp [radius, hLtop] at hr
    · have hmul : limsupRoot c * (r : ENNReal) < limsupRoot c * (limsupRoot c)⁻¹ :=
        ENNReal.mul_lt_mul_right hL hLtop hr
      rwa [ENNReal.mul_inv_cancel hL hLtop] at hmul

/-- Helper: eventually `‖c n‖ * r^n ≤ q^n` whenever `limsupRoot c * r < q`. -/
lemma eventually_term_le_pow {c : ℕ → ℂ} {r q : ℝ≥0}
    (h : limsupRoot c * (r : ENNReal) < (q : ENNReal)) :
    ∀ᶠ n : ℕ in atTop, ‖c n‖ * (r : ℝ) ^ n ≤ (q : ℝ) ^ n := by
  by_cases hr : r = 0
  · refine (eventually_ge_atTop 1).mono ?_
    intro n hn
    have hnpos : n ≠ 0 := Nat.ne_of_gt hn
    simp [hr, zero_pow hnpos]
  · have hr0 : (r : ENNReal) ≠ 0 := by exact_mod_cast hr
    have hrtop : (r : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
    have hL_lt : limsupRoot c < (q : ENNReal) / (r : ENNReal) :=
      (ENNReal.lt_div_iff_mul_lt (Or.inl hr0) (Or.inl hrtop)).mpr h
    have hev : ∀ᶠ n : ℕ in atTop,
        (‖c n‖₊ : ENNReal) ^ (1 / (n : ℝ)) < (q : ENNReal) / (r : ENNReal) :=
      eventually_lt_of_limsup_lt hL_lt
    refine (hev.and (eventually_ge_atTop 1)).mono ?_
    intro n ⟨hn_lt, hn_ge⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
    have hpow : ((‖c n‖₊ : ENNReal) ^ (1 / (n : ℝ))) ^ (n : ℝ) ≤
        ((q : ENNReal) / (r : ENNReal)) ^ (n : ℝ) :=
      ENNReal.rpow_le_rpow hn_lt.le hn_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hn_pos.ne', ENNReal.rpow_one] at hpow
    have hpow_nat : (‖c n‖₊ : ENNReal) ≤ ((q / r : ℝ≥0) : ENNReal) ^ n := by
      rw [← ENNReal.coe_div hr, ENNReal.rpow_natCast] at hpow
      exact hpow
    have hnn : ‖c n‖₊ ≤ (q / r) ^ n := by exact_mod_cast hpow_nat
    have hreal : ‖c n‖ ≤ ((q : ℝ) / (r : ℝ)) ^ n := by exact_mod_cast hnn
    rw [div_pow] at hreal
    have hrn_pos : (0 : ℝ) < (r : ℝ) ^ n := pow_pos (by exact_mod_cast pos_iff_ne_zero.mpr hr) n
    exact (le_div_iff₀ hrn_pos).mp hreal

/-! ## Zone 3: Interior absolute convergence -/

/-- **Interior Absolute Convergence:**
If `(‖z‖₊ : ENNReal) < radius c`, then `∑ c n * z ^ n` converges absolutely and in `ℂ`. -/
theorem abs_converges_inside
    {c : ℕ → ℂ} {z : ℂ}
    (hz : (‖z‖₊ : ENNReal) < radius c) :
    Summable (fun n => ‖c n * z ^ n‖) ∧ Summable (fun n => c n * z ^ n) := by
  have hmul : limsupRoot c * (‖z‖₊ : ENNReal) < 1 := limsupRoot_mul_lt_one hz
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℝ≥0, limsupRoot c * (‖z‖₊ : ENNReal) < (q : ENNReal) ∧ q < 1 := by
    obtain ⟨x, hx1, hx2⟩ := exists_between hmul
    refine ⟨x.toNNReal, ?_, ?_⟩
    · rwa [ENNReal.coe_toNNReal (ne_top_of_lt hx2)]
    · have : (x.toNNReal : ENNReal) < (1 : ENNReal) := by
        rwa [ENNReal.coe_toNNReal (ne_top_of_lt hx2)]
      exact_mod_cast this
  have hev : ∀ᶠ n : ℕ in atTop, ‖c n * z ^ n‖ ≤ (q : ℝ) ^ n := by
    refine (eventually_term_le_pow hq1).mono ?_
    intro n hn
    simpa [norm_mul, norm_pow] using hn
  have hgeom : Summable (fun n : ℕ => (q : ℝ) ^ n) :=
    summable_geometric_of_lt_one q.coe_nonneg (by exact_mod_cast hq2)
  have hsum_norm : Summable (fun n => ‖c n * z ^ n‖) :=
    hgeom.of_norm_bounded_eventually
      (by
        rw [Nat.cofinite_eq_atTop]
        exact hev.mono fun n hn => by simpa [abs_of_nonneg (norm_nonneg _)] using hn)
  exact ⟨hsum_norm, hsum_norm.of_norm⟩

/-! ## Zone 4: Uniform convergence on closed subdisks -/

/-- **Uniform Convergence on Closed Subdisks:**
For any `R₀ : ℝ≥0` with `(R₀ : ENNReal) < radius c`, the power series `∑ c n * z ^ n`
converges uniformly on `Metric.closedBall (0 : ℂ) (R₀ : ℝ)`. -/
theorem uniform_converges_closedBall
    {c : ℕ → ℂ} {R₀ : ℝ≥0}
    (hR₀ : (R₀ : ENNReal) < radius c) :
    TendstoUniformlyOn
      (fun (s : Finset ℕ) (z : ℂ) => ∑ n ∈ s, c n * z ^ n)
      (fun z : ℂ => ∑' n, c n * z ^ n)
      atTop
      (Metric.closedBall (0 : ℂ) (R₀ : ℝ)) := by
  have hmul : limsupRoot c * (R₀ : ENNReal) < 1 := limsupRoot_mul_lt_one hR₀
  obtain ⟨q, hq1, hq2⟩ : ∃ q : ℝ≥0, limsupRoot c * (R₀ : ENNReal) < (q : ENNReal) ∧ q < 1 := by
    obtain ⟨x, hx1, hx2⟩ := exists_between hmul
    refine ⟨x.toNNReal, ?_, ?_⟩
    · rwa [ENNReal.coe_toNNReal (ne_top_of_lt hx2)]
    · have : (x.toNNReal : ENNReal) < (1 : ENNReal) := by
        rwa [ENNReal.coe_toNNReal (ne_top_of_lt hx2)]
      exact_mod_cast this
  have hev : ∀ᶠ n : ℕ in atTop, ‖c n‖ * (R₀ : ℝ) ^ n ≤ (q : ℝ) ^ n :=
    eventually_term_le_pow hq1
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let u : ℕ → ℝ := fun n => if n < N then ‖c n‖ * (R₀ : ℝ) ^ n else (q : ℝ) ^ n
  have hgeom : Summable (fun n : ℕ => (q : ℝ) ^ n) :=
    summable_geometric_of_lt_one q.coe_nonneg (by exact_mod_cast hq2)
  have hu_sum : Summable u := by
    refine hgeom.of_norm_bounded_eventually ?_
    rw [Nat.cofinite_eq_atTop]
    refine (eventually_ge_atTop N).mono ?_
    intro n hn
    have hlt : ¬ n < N := not_lt_of_ge hn
    simp [u, hlt]
  have hbound : ∀ n : ℕ, ∀ z ∈ Metric.closedBall (0 : ℂ) (R₀ : ℝ), ‖c n * z ^ n‖ ≤ u n := by
    intro n z hz
    have hzn : ‖z‖ ≤ (R₀ : ℝ) := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have h1 : ‖c n * z ^ n‖ ≤ ‖c n‖ * (R₀ : ℝ) ^ n := by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzn n) (norm_nonneg _)
    by_cases hlt : n < N
    · simpa [u, hlt] using h1
    · simpa [u, hlt] using le_trans h1 (hN n (le_of_not_gt hlt))
  exact tendstoUniformlyOn_tsum hu_sum hbound

/-! ## Zone 5: Exterior divergence & combined theorem -/

/-- **Exterior Divergence:**
If `radius c < (‖z‖₊ : ENNReal)`, then `∑ c n * z ^ n` diverges. -/
theorem diverges_outside
    {c : ℕ → ℂ} {z : ℂ}
    (hz : radius c < (‖z‖₊ : ENNReal)) :
    ¬ Summable (fun n => c n * z ^ n) := by
  intro hsum
  have hz_ne : z ≠ 0 := by
    intro h0
    simp [h0] at hz
  have hz0 : (‖z‖₊ : ENNReal) ≠ 0 := ENNReal.coe_ne_zero.mpr (nnNorm_ne_zero_iff.mpr hz_ne)
  have h1_lt : (1 : ENNReal) < limsupRoot c * (‖z‖₊ : ENNReal) := by
    by_cases hL : limsupRoot c = 0
    · simp [radius, hL] at hz
    · by_cases hLtop : limsupRoot c = ⊤
      · simp [hLtop, ENNReal.top_mul hz0]
      · have hmul : limsupRoot c * (limsupRoot c)⁻¹ < limsupRoot c * (‖z‖₊ : ENNReal) :=
          ENNReal.mul_lt_mul_right hL hLtop hz
        rwa [ENNReal.mul_inv_cancel hL hLtop] at hmul
  have hfreq : ∃ᶠ n : ℕ in atTop,
      (‖z‖₊ : ENNReal)⁻¹ < (‖c n‖₊ : ENNReal) ^ (1 / (n : ℝ)) := by
    have hztop : (‖z‖₊ : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
    have hinv_lt : (‖z‖₊ : ENNReal)⁻¹ < limsupRoot c := by
      rw [← one_div]
      exact (ENNReal.div_lt_iff (Or.inl hz0) (Or.inl hztop)).mpr h1_lt
    exact frequently_lt_of_lt_limsup (by isBoundedDefault) hinv_lt
  have hnorm_ge : ∃ᶠ n : ℕ in atTop, 1 ≤ ‖c n * z ^ n‖ := by
    refine (hfreq.and_eventually (eventually_ge_atTop 1)).mono ?_
    intro n ⟨hn_lt, hn_ge⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge
    have hpow : ((‖z‖₊ : ENNReal)⁻¹) ^ (n : ℝ) ≤
        ((‖c n‖₊ : ENNReal) ^ (1 / (n : ℝ))) ^ (n : ℝ) :=
      ENNReal.rpow_le_rpow hn_lt.le hn_pos.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hn_pos.ne', ENNReal.rpow_one,
      ENNReal.rpow_natCast] at hpow
    have hmul : (1 : ENNReal) ≤ (‖c n‖₊ : ENNReal) * (‖z‖₊ : ENNReal) ^ n := by
      calc (1 : ENNReal)
          = (‖z‖₊ : ENNReal)⁻¹ ^ n * (‖z‖₊ : ENNReal) ^ n := by
              rw [← mul_pow, ENNReal.inv_mul_cancel hz0 ENNReal.coe_ne_top, one_pow]
        _ ≤ (‖c n‖₊ : ENNReal) * (‖z‖₊ : ENNReal) ^ n :=
              mul_le_mul_left hpow _
    have hnn : (1 : ℝ≥0) ≤ ‖c n‖₊ * ‖z‖₊ ^ n := by exact_mod_cast hmul
    simpa [norm_mul, norm_pow] using (show (1 : ℝ) ≤ (‖c n‖₊ : ℝ) * (‖z‖₊ : ℝ) ^ n by exact_mod_cast hnn)
  have htend : Tendsto (fun n => ‖c n * z ^ n‖) atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have hev_lt : ∀ᶠ n : ℕ in atTop, ‖c n * z ^ n‖ < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  exact (hnorm_ge.and_eventually hev_lt).exists.elim fun _ ⟨h1, h2⟩ => not_lt_of_ge h1 h2

/-- **Cauchy-Hadamard Radius Formula and Convergence Disk (Combined):**
With `R = radius c = (limsup_{n→∞} ‖c n‖^{1/n})⁻¹`:
1. For `‖z‖ < R`, `∑ c n * z ^ n` converges absolutely (and hence converges).
2. For `0 ≤ R₀ < R`, `∑ c n * z ^ n` converges uniformly on `Metric.closedBall 0 R₀`.
3. For `‖z‖ > R`, `∑ c n * z ^ n` diverges. -/
theorem cauchy_hadamard_radius_formula (c : ℕ → ℂ) :
    (∀ z : ℂ, (‖z‖₊ : ENNReal) < radius c →
      Summable (fun n => ‖c n * z ^ n‖) ∧ Summable (fun n => c n * z ^ n)) ∧
    (∀ R₀ : ℝ≥0, (R₀ : ENNReal) < radius c →
      TendstoUniformlyOn
        (fun (s : Finset ℕ) (z : ℂ) => ∑ n ∈ s, c n * z ^ n)
        (fun z : ℂ => ∑' n, c n * z ^ n)
        atTop
        (Metric.closedBall (0 : ℂ) (R₀ : ℝ))) ∧
    (∀ z : ℂ, radius c < (‖z‖₊ : ENNReal) →
      ¬ Summable (fun n => c n * z ^ n)) :=
  ⟨fun _ hz => abs_converges_inside hz,
   fun _ hR₀ => uniform_converges_closedBall hR₀,
   fun _ hz => diverges_outside hz⟩

/-! ## Zone 6: Non-vacuity witness -/

/-- For the geometric series `c n = 1`, `limsupRoot = 1` and `radius = 1`. -/
lemma geometric_radius_eq_one :
    limsupRoot (fun _ : ℕ => (1 : ℂ)) = 1 ∧ radius (fun _ : ℕ => (1 : ℂ)) = 1 := by
  have hL : limsupRoot (fun _ : ℕ => (1 : ℂ)) = 1 := by
    simp [limsupRoot]
  exact ⟨hL, by simp [radius, hL]⟩

/-! ## Zone 7: Sensitivity counterexample -/

/-- **Boundary Sensitivity Counterexample:**
For `c n = 1` and `z = 1`, `(‖z‖₊ : ENNReal) = radius c = 1`, yet `∑ c n * z ^ n` diverges. -/
theorem boundary_not_summable :
    ((‖(1 : ℂ)‖₊ : ENNReal) = radius (fun _ : ℕ => (1 : ℂ))) ∧
    ¬ Summable (fun n : ℕ => (1 : ℂ) * (1 : ℂ) ^ n) := by
  refine ⟨?_, ?_⟩
  · simp [geometric_radius_eq_one.2]
  · intro hsum
    have htend : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 0) := by
      simpa using hsum.tendsto_atTop_zero
    have : (1 : ℂ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    norm_num at this

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardRadiusFormula
