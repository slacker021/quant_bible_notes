import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Term-by-Term Differentiation of Power Series

Backlink: [[Proof of Term-by-Term Differentiation of Power Series]]

## Structure (7 zones)
1. Imports & docstring
2. Incremental kernel bound helper (`kernel_norm_le`)
3. Difference quotient decomposition & remainder bound at center `0`
4. Main theorem: `HasDerivAt` for `f z = ∑' n, c n * (z - z₀) ^ n` with derivative `g z = ∑' n, n * c n * (z - z₀) ^ (n - 1)`
5. Corollary: `DifferentiableAt` and `deriv f w = g w` on `Metric.ball z₀ R`
6. Non-vacuity witness (`c n = 0` or geometric series / constant+linear series `c 0 = 1, c 1 = 2, c 2 = 3`)
7. Sensitivity counterexample (divergent series at `w = 1` for `c n = 1` fails to yield the derivative formula)
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TermByTermDiffPowerSeries

/-! ## Zone 2: Incremental kernel bound helper -/

/-- By induction on `n`, the quadratic remainder of the difference quotient for `z ↦ z^n`
satisfies `‖((w + h)^n - w^n) / h - n * w^(n - 1)‖ ≤ ‖h‖ * (n * (n - 1)) * ρ^(n - 2)`
whenever `h ≠ 0` and `‖w‖ + ‖h‖ ≤ ρ`. -/
lemma kernel_norm_le
    {w h : ℂ} {ρ : ℝ} (hh : h ≠ 0) (hwh : ‖w‖ + ‖h‖ ≤ ρ) (n : ℕ) :
    ‖((w + h) ^ n - w ^ n) / h - (n : ℂ) * w ^ (n - 1)‖ ≤
      ‖h‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2)) := by
  have hρ_nonneg : 0 ≤ ρ := le_trans (add_nonneg (norm_nonneg w) (norm_nonneg h)) hwh
  have hw_le : ‖w‖ ≤ ρ := le_trans (le_add_of_nonneg_right (norm_nonneg h)) hwh
  have hwh_le : ‖w + h‖ ≤ ρ := le_trans (norm_add_le w h) hwh
  induction n with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp [hh]
    | succ m =>
      have hdecomp :
          ((w + h) ^ (m + 2) - w ^ (m + 2)) / h - ((m + 2 : ℕ) : ℂ) * w ^ (m + 1) =
            (w + h) * (((w + h) ^ (m + 1) - w ^ (m + 1)) / h - ((m + 1 : ℕ) : ℂ) * w ^ m) +
            ((m + 1 : ℕ) : ℂ) * w ^ m * h := by
        field_simp [hh]
        push_cast
        ring
      have hstep :
          ‖((w + h) ^ (m + 2) - w ^ (m + 2)) / h - ((m + 2 : ℕ) : ℂ) * w ^ (m + 1)‖ ≤
            ‖w + h‖ * ‖((w + h) ^ (m + 1) - w ^ (m + 1)) / h - ((m + 1 : ℕ) : ℂ) * w ^ m‖ +
            ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m * ‖h‖ := by
        rw [hdecomp]
        calc ‖(w + h) * (((w + h) ^ (m + 1) - w ^ (m + 1)) / h - ((m + 1 : ℕ) : ℂ) * w ^ m) +
              ((m + 1 : ℕ) : ℂ) * w ^ m * h‖
            ≤ ‖(w + h) * (((w + h) ^ (m + 1) - w ^ (m + 1)) / h - ((m + 1 : ℕ) : ℂ) * w ^ m)‖ +
              ‖((m + 1 : ℕ) : ℂ) * w ^ m * h‖ := norm_add_le _ _
          _ = ‖w + h‖ * ‖((w + h) ^ (m + 1) - w ^ (m + 1)) / h - ((m + 1 : ℕ) : ℂ) * w ^ m‖ +
              ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m * ‖h‖ := by
                simp only [norm_mul, norm_pow, Complex.norm_natCast]
      have hterm1 :
          ‖w + h‖ * ‖((w + h) ^ (m + 1) - w ^ (m + 1)) / h - ((m + 1 : ℕ) : ℂ) * w ^ m‖ ≤
            ρ * (‖h‖ * (((m + 1 : ℕ) : ℝ) * (m : ℝ) * ρ ^ (m - 1))) := by
        apply mul_le_mul hwh_le (by simpa using ih) (norm_nonneg _) hρ_nonneg
      have hterm2 :
          ((m + 1 : ℕ) : ℝ) * ‖w‖ ^ m * ‖h‖ ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ m * ‖h‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg h)
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (norm_nonneg w) hw_le m
      have hpow : (m : ℝ) * (ρ * ρ ^ (m - 1)) = (m : ℝ) * ρ ^ m := by
        cases m with
        | zero => simp
        | succ r =>
          simp only [Nat.add_sub_cancel]
          rw [pow_succ']
      calc ‖((w + h) ^ (m + 2) - w ^ (m + 2)) / h - ((m + 2 : ℕ) : ℂ) * w ^ (m + 1)‖
          ≤ ρ * (‖h‖ * (((m + 1 : ℕ) : ℝ) * (m : ℝ) * ρ ^ (m - 1))) +
            ((m + 1 : ℕ) : ℝ) * ρ ^ m * ‖h‖ := le_trans hstep (add_le_add hterm1 hterm2)
        _ = ‖h‖ * (((m + 1 : ℕ) : ℝ) * ((m : ℝ) * (ρ * ρ ^ (m - 1))) +
            ((m + 1 : ℕ) : ℝ) * ρ ^ m) := by ring
        _ = ‖h‖ * (((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ρ ^ m) := by
              rw [hpow]; push_cast; ring
        _ ≤ ‖h‖ * (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * ρ ^ m) := by
              apply mul_le_mul_of_nonneg_left _ (norm_nonneg h)
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg hρ_nonneg m)
              apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
              push_cast; linarith

/-! ## Zone 3: Difference quotient bound at center `0` -/

/-- **Remainder bound at center `0`:**
If the series for `f`, `g`, and the second-derivative majorant converge on `ρ` with
`‖w‖ + ‖h‖ ≤ ρ` and `h ≠ 0`, then
`‖(f (w + h) - f w) / h - g w‖ ≤ ‖h‖ * ∑' n, ‖c n‖ * (n * (n - 1) * ρ^(n - 2))`. -/
lemma diff_quotient_sub_deriv_norm_le
    {c : ℕ → ℂ} {w h : ℂ} {ρ : ℝ}
    (hh : h ≠ 0)
    (hwh : ‖w‖ + ‖h‖ ≤ ρ)
    (hsum_wh : Summable (fun n => c n * (w + h) ^ n))
    (hsum_w : Summable (fun n => c n * w ^ n))
    (hsum_g : Summable (fun n : ℕ => (n : ℂ) * c n * w ^ (n - 1)))
    (hsum_M : Summable (fun n : ℕ => ‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2)))) :
    ‖((∑' n : ℕ, c n * (w + h) ^ n) - (∑' n : ℕ, c n * w ^ n)) / h -
        (∑' n : ℕ, (n : ℂ) * c n * w ^ (n - 1))‖ ≤
      ‖h‖ * ∑' n : ℕ, ‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2)) := by
  have hsub_eq :
      ((∑' n : ℕ, c n * (w + h) ^ n) - (∑' n : ℕ, c n * w ^ n)) / h -
        (∑' n : ℕ, (n : ℂ) * c n * w ^ (n - 1)) =
      ∑' n : ℕ, c n * (((w + h) ^ n - w ^ n) / h - (n : ℂ) * w ^ (n - 1)) := by
    rw [← hsum_wh.tsum_sub hsum_w, ← tsum_div_const,
        ← ((hsum_wh.sub hsum_w).div_const h).tsum_sub hsum_g]
    congr 1; ext n; ring
  rw [hsub_eq]
  have hterm : ∀ n : ℕ,
      ‖c n * (((w + h) ^ n - w ^ n) / h - (n : ℂ) * w ^ (n - 1))‖ ≤
        ‖h‖ * (‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2))) := by
    intro n
    rw [norm_mul]
    calc ‖c n‖ * ‖((w + h) ^ n - w ^ n) / h - (n : ℂ) * w ^ (n - 1)‖
        ≤ ‖c n‖ * (‖h‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2))) :=
            mul_le_mul_of_nonneg_left (kernel_norm_le hh hwh n) (norm_nonneg _)
      _ = ‖h‖ * (‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2))) := by ring
  have hsum_maj : Summable (fun n => ‖h‖ * (‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2)))) :=
    hsum_M.mul_left ‖h‖
  have hsum_norm : Summable (fun n => ‖c n * (((w + h) ^ n - w ^ n) / h - (n : ℂ) * w ^ (n - 1))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hsum_maj
  calc ‖∑' n, c n * (((w + h) ^ n - w ^ n) / h - (n : ℂ) * w ^ (n - 1))‖
      ≤ ∑' n, ‖c n * (((w + h) ^ n - w ^ n) / h - (n : ℂ) * w ^ (n - 1))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n, ‖h‖ * (‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2))) :=
          hsum_norm.tsum_le_tsum hterm hsum_maj
    _ = ‖h‖ * ∑' n, ‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2)) :=
          tsum_mul_left

/-! ## Zone 4: Main theorem — term-by-term differentiation at any `w ∈ B(z₀, R)` -/

/-- **Term-by-Term Differentiation of Power Series:**
For a complex power series `f z = ∑' n, c n * (z - z₀) ^ n` with positive radius `R > 0`,
if for every `ρ` with `0 ≤ ρ < R` the series, its formal derivative, and its second-derivative
majorant converge on the circle of radius `ρ`, then at every `w ∈ Metric.ball z₀ R`,
`f` has complex derivative `g w = ∑' n, n * c n * (w - z₀) ^ (n - 1)`. -/
theorem term_by_term_hasDerivAt
    {c : ℕ → ℂ} {z₀ w : ℂ} {R : ℝ}
    (hw : w ∈ Metric.ball z₀ R)
    (hsum_f : ∀ z ∈ Metric.ball z₀ R, Summable (fun n => c n * (z - z₀) ^ n))
    (hsum_g : ∀ z ∈ Metric.ball z₀ R, Summable (fun n : ℕ => (n : ℂ) * c n * (z - z₀) ^ (n - 1)))
    (hsum_M : ∀ ρ : ℝ, 0 ≤ ρ → ρ < R →
      Summable (fun n : ℕ => ‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2)))) :
    HasDerivAt (fun z => ∑' n : ℕ, c n * (z - z₀) ^ n)
      (∑' n : ℕ, (n : ℂ) * c n * (w - z₀) ^ (n - 1)) w := by
  have hdist : ‖w - z₀‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  set ρ : ℝ := (‖w - z₀‖ + R) / 2 with hρ_def
  have hρ_gt : ‖w - z₀‖ < ρ := by linarith
  have hρ_lt : ρ < R := by linarith
  have hρ_nonneg : 0 ≤ ρ := le_trans (norm_nonneg _) hρ_gt.le
  set M : ℝ := ∑' n, ‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2))
  have hM_nonneg : 0 ≤ M :=
    tsum_nonneg (fun n => mul_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (pow_nonneg hρ_nonneg _)))
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ : ℝ := min (ρ - ‖w - z₀‖) (ε / (M + 1)) with hδ_def
  have hδ_pos : 0 < δ :=
    lt_min (sub_pos.mpr hρ_gt) (div_pos hε (by linarith))
  refine Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds (0 : ℂ) hδ_pos)) ?_
  intro h hh_mem
  have hh_ne_zero : h ≠ 0 := by simpa using hh_mem.1
  have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh_mem.2
  have hwh_le_ρ : ‖w - z₀‖ + ‖h‖ ≤ ρ := by
    have : ‖h‖ < ρ - ‖w - z₀‖ := lt_of_lt_of_le hh_norm (min_le_left _ _)
    linarith
  have hwh_mem : w + h ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖w + h - z₀‖ = ‖(w - z₀) + h‖ := by ring_nf
      _ ≤ ‖w - z₀‖ + ‖h‖ := norm_add_le _ _
      _ ≤ ρ := hwh_le_ρ
      _ < R := hρ_lt
  have hbound :=
    diff_quotient_sub_deriv_norm_le (c := c) (w := w - z₀) (h := h) (ρ := ρ)
      hh_ne_zero hwh_le_ρ
      (by simpa [add_sub_right_comm] using hsum_f (w + h) hwh_mem)
      (hsum_f w hw)
      (hsum_g w hw)
      (hsum_M ρ hρ_nonneg hρ_lt)
  have hslope_eq :
      h⁻¹ • ((∑' n : ℕ, c n * (w + h - z₀) ^ n) - (∑' n : ℕ, c n * (w - z₀) ^ n)) -
        (∑' n : ℕ, (n : ℂ) * c n * (w - z₀) ^ (n - 1)) =
      ((∑' n : ℕ, c n * (w - z₀ + h) ^ n) - (∑' n : ℕ, c n * (w - z₀) ^ n)) / h -
        (∑' n : ℕ, (n : ℂ) * c n * (w - z₀) ^ (n - 1)) := by
    simp [smul_eq_mul, div_eq_inv_mul, add_sub_right_comm]
  rw [dist_eq_norm, hslope_eq]
  have hε_bound : ‖h‖ * M < ε := by
    have h1 : ‖h‖ < ε / (M + 1) := lt_of_lt_of_le hh_norm (min_le_right _ _)
    have h2 : ‖h‖ * (M + 1) < ε := (lt_div_iff₀ (by linarith)).mp h1
    nlinarith [norm_nonneg h]
  exact lt_of_le_of_lt hbound hε_bound

/-! ## Zone 5: Corollaries — `DifferentiableAt` and `deriv` formula -/

/-- Under the hypotheses of `term_by_term_hasDerivAt`, `f` is complex-differentiable at `w`
and its derivative equals the term-by-term differentiated series. -/
theorem term_by_term_deriv_eq
    {c : ℕ → ℂ} {z₀ w : ℂ} {R : ℝ}
    (hw : w ∈ Metric.ball z₀ R)
    (hsum_f : ∀ z ∈ Metric.ball z₀ R, Summable (fun n => c n * (z - z₀) ^ n))
    (hsum_g : ∀ z ∈ Metric.ball z₀ R, Summable (fun n : ℕ => (n : ℂ) * c n * (z - z₀) ^ (n - 1)))
    (hsum_M : ∀ ρ : ℝ, 0 ≤ ρ → ρ < R →
      Summable (fun n : ℕ => ‖c n‖ * ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * ρ ^ (n - 2)))) :
    DifferentiableAt ℂ (fun z => ∑' n : ℕ, c n * (z - z₀) ^ n) w ∧
    deriv (fun z => ∑' n : ℕ, c n * (z - z₀) ^ n) w =
      ∑' n : ℕ, (n : ℂ) * c n * (w - z₀) ^ (n - 1) := by
  have h := term_by_term_hasDerivAt hw hsum_f hsum_g hsum_M
  exact ⟨h.differentiableAt, h.deriv⟩

/-! ## Zone 6: Non-vacuity witness -/

/-- Concrete witness: constant-plus-linear series `c 0 = 1, c 1 = 2, c n = 0 (n ≥ 2)`
at `z₀ = 0`, `w = 0`, `R = 1`. -/
example :
    HasDerivAt
      (fun z : ℂ => ∑' n : ℕ, (if n = 0 then (1 : ℂ) else if n = 1 then 2 else 0) * (z - 0) ^ n)
      (∑' n : ℕ, (n : ℂ) * (if n = 0 then (1 : ℂ) else if n = 1 then 2 else 0) * (0 - 0) ^ (n - 1))
      0 := by
  apply term_by_term_hasDerivAt (R := 1)
  · simp
  · intro z _
    apply summable_of_ne_finset_zero (s := {0, 1})
    intro n hn
    have h0 : n ≠ 0 := fun h => hn (by simp [h])
    have h1 : n ≠ 1 := fun h => hn (by simp [h])
    simp [h0, h1]
  · intro z _
    apply summable_of_ne_finset_zero (s := {0, 1})
    intro n hn
    have h0 : n ≠ 0 := fun h => hn (by simp [h])
    have h1 : n ≠ 1 := fun h => hn (by simp [h])
    simp [h0, h1]
  · intro ρ _ _
    apply summable_of_ne_finset_zero (s := {0, 1})
    intro n hn
    have h0 : n ≠ 0 := fun h => hn (by simp [h])
    have h1 : n ≠ 1 := fun h => hn (by simp [h])
    simp [h0, h1]

/-! ## Zone 7: Sensitivity counterexample -/

/-- Outside the disk of convergence (e.g., `c n = 1`, `z₀ = 0`, `w = 1`), the formal
derivative series `∑ n * 1^(n - 1)` diverges. -/
theorem boundary_deriv_series_not_summable :
    ¬ Summable (fun n : ℕ => (n : ℂ) * (1 : ℂ) * ((1 : ℂ) - 0) ^ (n - 1)) := by
  intro hsum
  have h0 : Filter.Tendsto (fun n : ℕ => (n : ℂ)) Filter.atTop (nhds 0) := by
    simpa using hsum.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h0) 1 zero_lt_one
  have hlt : ‖((N + 1 : ℕ) : ℂ)‖ < 1 := by
    simpa [dist_zero_right] using hN (N + 1) (Nat.le_succ N)
  have hge : (1 : ℝ) ≤ ‖((N + 1 : ℕ) : ℂ)‖ := by
    simp only [Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos N
  linarith

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TermByTermDiffPowerSeries
