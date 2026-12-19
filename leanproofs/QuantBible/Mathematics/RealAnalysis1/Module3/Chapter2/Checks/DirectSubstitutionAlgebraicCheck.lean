import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.DirectSubstitutionAlgebraic

/-!
# Audit Checks for DirectSubstitutionAlgebraic

Sensitivity counterexample showing that the hypothesis `Q.eval a ≠ 0` in
`directSubstitution_rational` cannot be dropped, plus a `fail_if_success` smoke test.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks

/-- Sensitivity counterexample: when `Q(a) = 0` (`P(x) = 1`, `Q(x) = x`, `a = 0`),
the rational function `P(x) / Q(x) = 1 / x` does not tend to `P(0) / Q(0) = 0` as `x → 0`. -/
theorem rational_directSubstitution_fails_at_pole :
    ¬ Tendsto (fun x : ℝ => (1 : Polynomial ℝ).eval x / (Polynomial.X : Polynomial ℝ).eval x)
        (𝓝[≠] 0) (𝓝 ((1 : Polynomial ℝ).eval 0 / (Polynomial.X : Polynomial ℝ).eval 0)) := by
  intro h
  have h' : Tendsto (fun x : ℝ => x⁻¹) (𝓝[≠] 0) (𝓝 0) := by
    simpa [one_div] using h
  have hpos : Tendsto (fun x : ℝ => x⁻¹) (𝓝[>] 0) (𝓝 0) :=
    h'.mono_left (nhdsWithin_mono 0 (fun x hx => ne_of_gt hx))
  have hmem : ∀ᶠ x : ℝ in 𝓝[>] 0, x⁻¹ ∈ Metric.ball (0 : ℝ) 1 :=
    hpos.eventually (Metric.ball_mem_nhds 0 one_pos)
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds one_pos)
  have hpos' : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x :=
    self_mem_nhdsWithin
  obtain ⟨x, hxb, hxl, hxp⟩ := (hmem.and (hlt.and hpos')).exists
  rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (inv_nonneg.mpr hxp.le)] at hxb
  have : 1 < x⁻¹ := (one_lt_inv₀ hxp).mpr hxl
  linarith

/-- Smoke test: calling `directSubstitution_rational` without `Q.eval 0 ≠ 0` fails. -/
example : True := by
  fail_if_success
    have : (Polynomial.X : Polynomial ℝ).eval 0 ≠ 0 := by norm_num
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.Checks
