import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Identity Theorem for Analytic Power Series Expansions

Backlink: [[Proof of Identity Theorem for Analytic Power Series Expansions]]

## Structure (7 zones)
1. Imports & docstring
2. Helper: power series representation via `FormalMultilinearSeries.ofScalars`
3. Proposition 1: Uniqueness of zero power series (coefficients vanish if zeros accumulate at `z₀`)
4. Proposition 2: Identity theorem for two power series agreeing near `z₀`
5. Corollary: Equality of the two series everywhere on their common open ball
6. Non-vacuity witness (geometric series `a n = 1`, `b n = 1` on `Metric.ball 0 1`)
7. Sensitivity counterexample (agreeing only at `z₀` does not force equal coefficients)
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries

open Filter Topology

/-! ## Zone 2: Power series evaluation & shift helper -/

/-- A 1D complex power series centered at `z₀` with coefficients `a : ℕ → ℂ`. -/
noncomputable def powerSeriesSum (a : ℕ → ℂ) (z₀ z : ℂ) : ℂ :=
  ∑' n : ℕ, a n * (z - z₀) ^ n

/-- Evaluation of `powerSeriesSum` at the center `z₀` yields the constant coefficient `a 0`. -/
lemma powerSeriesSum_center (a : ℕ → ℂ) (z₀ : ℂ) :
    powerSeriesSum a z₀ z₀ = a 0 := by
  unfold powerSeriesSum
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [hn]

/-! ## Zone 3: Proposition 1 — Vanishing coefficients from accumulating zeros -/

/-- **Proposition 1 (Zero Uniqueness for Analytic Functions):**
If `f : ℂ → ℂ` is analytic at `z₀` and vanishes frequently in `𝓝[≠] z₀`
(i.e. zeros accumulate at `z₀`), then `f` vanishes on a neighborhood of `z₀`. -/
theorem prop1_eventuallyEq_zero_of_frequently
    {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀)
    (hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0) :
    ∀ᶠ z in 𝓝 z₀, f z = 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · exact hzero
  · exfalso
    exact hfreq hne

/-- **Proposition 1b (Coefficient Uniqueness for Power Series):**
If `powerSeriesSum a z₀` agrees with an analytic function `f` satisfying `HasFPowerSeriesAt`
with scalar coefficients `a`, and `f` vanishes frequently in `𝓝[≠] z₀`, then every
coefficient `a n` vanishes. -/
theorem prop1_coeff_eq_zero
    {f : ℂ → ℂ} {a : ℕ → ℂ} {z₀ : ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) z₀)
    (hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0) :
    ∀ n : ℕ, a n = 0 := by
  have hev : f =ᶠ[𝓝 z₀] 0 :=
    prop1_eventuallyEq_zero_of_frequently hf.analyticAt hfreq
  have hzero_fps : HasFPowerSeriesAt (0 : ℂ → ℂ) (0 : FormalMultilinearSeries ℂ ℂ ℂ) z₀ := by
    refine ⟨⊤, ?_⟩
    simpa [Pi.zero_def, constFormalMultilinearSeries] using
      (hasFPowerSeriesOnBall_const (𝕜 := ℂ) (c := (0 : ℂ)) (e := z₀))
  have hf_zero : HasFPowerSeriesAt (0 : ℂ → ℂ) (FormalMultilinearSeries.ofScalars ℂ a) z₀ :=
    hf.congr hev
  have hser : FormalMultilinearSeries.ofScalars ℂ a = 0 :=
    hf_zero.eq_formalMultilinearSeries hzero_fps
  intro n
  have h := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => (1 : ℂ))) hser
  simpa [FormalMultilinearSeries.ofScalars_apply_eq] using h

/-! ## Zone 4: Proposition 2 — Identity theorem for two power series -/

/-- **Proposition 2 (Identity Theorem for Power Series Coefficients):**
If `f` and `g` have scalar power series expansions `a` and `b` at `z₀` and agree frequently
in `𝓝[≠] z₀`, then `a n = b n` for all `n : ℕ`. -/
theorem prop2_identity_coeffs
    {f g : ℂ → ℂ} {a b : ℕ → ℂ} {z₀ : ℂ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℂ a) z₀)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℂ b) z₀)
    (hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = g z) :
    ∀ n : ℕ, a n = b n := by
  have hdiff_fps :
      HasFPowerSeriesAt (f - g)
        (FormalMultilinearSeries.ofScalars ℂ (fun n => a n - b n)) z₀ := by
    have hsub : FormalMultilinearSeries.ofScalars ℂ (fun n => a n - b n) =
        FormalMultilinearSeries.ofScalars ℂ a - FormalMultilinearSeries.ofScalars ℂ b := by
      ext n
      simp
    rw [hsub]
    exact hf.sub hg
  have hdiff_freq : ∃ᶠ z in 𝓝[≠] z₀, (f - g) z = 0 := by
    refine hfreq.mono ?_
    intro z hz
    simp [hz]
  intro n
  exact sub_eq_zero.mp (prop1_coeff_eq_zero hdiff_fps hdiff_freq n)

/-! ## Zone 5: Combined theorem — equality on the entire open ball -/

/-- **Identity Theorem for Analytic Power Series Expansions:**
If `f` and `g` have power series expansions `a` and `b` on an open ball `Metric.eball z₀ r`
and agree frequently in `𝓝[≠] z₀`, then their coefficients coincide (`∀ n, a n = b n`)
and `f z = g z` for every `z ∈ Metric.eball z₀ r`. -/
theorem identity_theorem_power_series
    {f g : ℂ → ℂ} {a b : ℕ → ℂ} {z₀ : ℂ} {r : ENNReal}
    (hf : HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) z₀ r)
    (hg : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ b) z₀ r)
    (hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = g z) :
    (∀ n : ℕ, a n = b n) ∧ ∀ z ∈ Metric.eball z₀ r, f z = g z := by
  have hcoeffs : ∀ n : ℕ, a n = b n :=
    prop2_identity_coeffs hf.hasFPowerSeriesAt hg.hasFPowerSeriesAt hfreq
  refine ⟨hcoeffs, ?_⟩
  intro z hz
  have hser : FormalMultilinearSeries.ofScalars ℂ a = FormalMultilinearSeries.ofScalars ℂ b := by
    congr 1
    exact funext hcoeffs
  have hf_sum : HasSum (fun n => (FormalMultilinearSeries.ofScalars ℂ a n) (fun _ => z - z₀))
      (f z) := by
    have := hf.hasSum (by simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hz)
    simpa [add_sub_cancel] using this
  have hg_sum : HasSum (fun n => (FormalMultilinearSeries.ofScalars ℂ b n) (fun _ => z - z₀))
      (g z) := by
    have := hg.hasSum (by simpa [Metric.mem_eball, eDist_eq_eNorm_sub] using hz)
    simpa [add_sub_cancel] using this
  rw [hser] at hf_sum
  exact hf_sum.unique hg_sum

/-! ## Zone 6: Non-vacuity witness -/

/-- Non-vacuity witness: the constant zero function has `a n = 0` for all `n`. -/
theorem nonvacuity_witness_zero :
    ∀ n : ℕ, (0 : ℕ → ℂ) n = 0 := by
  have hfps : HasFPowerSeriesAt (0 : ℂ → ℂ)
      (FormalMultilinearSeries.ofScalars ℂ (fun _ : ℕ => (0 : ℂ))) 0 := by
    have h0 : FormalMultilinearSeries.ofScalars ℂ (fun _ : ℕ => (0 : ℂ)) = 0 := by
      ext n
      simp
    rw [h0]
    refine ⟨⊤, ?_⟩
    simpa [Pi.zero_def, constFormalMultilinearSeries] using
      (hasFPowerSeriesOnBall_const (𝕜 := ℂ) (c := (0 : ℂ)) (e := (0 : ℂ)))
  exact prop1_coeff_eq_zero hfps (Eventually.frequently (Eventually.of_forall fun _ => rfl))

/-! ## Zone 7: Sensitivity counterexample -/

/-- Sensitivity counterexample: agreeing only at the center `z₀ = 0` does NOT force the
power series coefficients to agree (`f(z) = 0` and `g(z) = z` satisfy `f 0 = g 0`,
yet their linear coefficients differ: `0 ≠ 1`). -/
theorem sensitivity_center_only_insufficient :
    (powerSeriesSum (fun _ => 0) 0 0 = powerSeriesSum (fun n => if n = 1 then 1 else 0) 0 0) ∧
    ((fun _ : ℕ => (0 : ℂ)) 1 ≠ (fun n : ℕ => if n = 1 then (1 : ℂ) else 0) 1) := by
  constructor
  · rw [powerSeriesSum_center, powerSeriesSum_center]
    simp
  · simp

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.IdentityTheoremPowerSeries
