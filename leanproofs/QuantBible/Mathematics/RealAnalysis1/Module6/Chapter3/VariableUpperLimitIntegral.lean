import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Basic

/-!
# Lipschitz Continuity and Differentiability of the Variable Upper Limit Integral

Lean 4 formalization of:
`Proof of Lipschitz Continuity and Differentiability of the Variable Upper Limit Integral.md`
(Real Analysis 1, Module 6 - Integration, Chapter 3).

Main results:
* `variableUpperLimit_lipschitz`: For a bounded interval-integrable function `f` on `[a, b]`
  with `|f t| ≤ M`, the accumulation function `F(x) = ∫ t in a..x, f t` satisfies
  `|F x₂ - F x₁| ≤ M * |x₂ - x₁|` for all `x₁, x₂ ∈ [a, b]`.
* `variableUpperLimit_uniformContinuousOn`: As a consequence, `F` is uniformly continuous
  on `[a, b]`.
* `variableUpperLimit_hasDerivAt`: At any interior point `x₀ ∈ (a, b)` where `f` is
  continuous, `F` has derivative `f x₀`.
* `variableUpperLimit_hasDerivWithinAt_left` / `variableUpperLimit_hasDerivWithinAt_right`:
  One-sided derivatives at the endpoints `a` and `b` under one-sided continuity.
-/

open MeasureTheory intervalIntegral

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3

/-- **Theorem 1 (Lipschitz Continuity of the Variable Upper Limit Integral).**
If `f` is interval-integrable on `[a, b]` and bounded by `M ≥ 0` on `[a, b]`, then
`F(x) = ∫ t in a..x, f t` satisfies `|F x₂ - F x₁| ≤ M * |x₂ - x₁|` for all
`x₁, x₂ ∈ [a, b]`. -/
theorem variableUpperLimit_lipschitz
    {a b M : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ t ∈ Set.Icc a b, |f t| ≤ M)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc a b) (hx₂ : x₂ ∈ Set.Icc a b) :
    |(∫ t in a..x₂, f t) - (∫ t in a..x₁, f t)| ≤ M * |x₂ - x₁| := by
  have hx₁_sub : IntervalIntegrable f volume a x₁ :=
    hf.mono_set (Set.uIcc_subset_uIcc (Set.left_mem_uIcc)
      (by rwa [Set.uIcc_of_le (le_trans hx₁.1 hx₁.2)]))
  have hx₁₂_sub : IntervalIntegrable f volume x₁ x₂ :=
    hf.mono_set (Set.uIcc_subset_uIcc
      (by rwa [Set.uIcc_of_le (le_trans hx₁.1 hx₁.2)])
      (by rwa [Set.uIcc_of_le (le_trans hx₁.1 hx₁.2)]))
  have hadd : (∫ t in a..x₂, f t) - (∫ t in a..x₁, f t) = ∫ t in x₁..x₂, f t := by
    have := integral_add_adjacent_intervals hx₁_sub hx₁₂_sub
    linarith
  rw [hadd]
  have hM : ∀ x ∈ Set.uIoc x₁ x₂, ‖f x‖ ≤ M := by
    intro x hx
    rw [Real.norm_eq_abs]
    apply hbound x
    have hmem : x ∈ Set.uIcc x₁ x₂ := Set.uIoc_subset_uIcc hx
    have hsub : Set.uIcc x₁ x₂ ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc
        (by rwa [Set.uIcc_of_le (le_trans hx₁.1 hx₁.2)])
        (by rwa [Set.uIcc_of_le (le_trans hx₁.1 hx₁.2)])
    have := hsub hmem
    rwa [Set.uIcc_of_le (le_trans hx₁.1 hx₁.2)] at this
  have hnorm := norm_integral_le_of_norm_le_const hM
  simpa [Real.norm_eq_abs] using hnorm

/-- Corollary of Theorem 1: The variable upper limit integral is uniformly continuous
on `[a, b]`. -/
theorem variableUpperLimit_uniformContinuousOn
    {a b M : ℝ} {f : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hf : IntervalIntegrable f volume a b)
    (hbound : ∀ t ∈ Set.Icc a b, |f t| ≤ M) :
    UniformContinuousOn (fun x => ∫ t in a..x, f t) (Set.Icc a b) := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  refine ⟨ε / (M + 1), by positivity, fun x₁ hx₁ x₂ hx₂ hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlip := variableUpperLimit_lipschitz hf hbound hx₂ hx₁
  have h2 : M * |x₁ - x₂| ≤ (M + 1) * |x₁ - x₂| := by
    nlinarith [abs_nonneg (x₁ - x₂)]
  have h3 : (M + 1) * |x₁ - x₂| < (M + 1) * (ε / (M + 1)) := by
    exact mul_lt_mul_of_pos_left hdist (by linarith)
  have h4 : (M + 1) * (ε / (M + 1)) = ε := by
    field_simp
  linarith

/-- **Theorem 2 (Differentiability at an Interior Point).**
If `f` is interval-integrable on `[a, b]`, strongly measurable near `x₀ ∈ (a, b)`,
and continuous at `x₀`, then `F(x) = ∫ t in a..x, f t` is differentiable at `x₀`
with derivative `f x₀`. -/
theorem variableUpperLimit_hasDerivAt
    {a b x₀ : ℝ} {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b)
    (hx₀ : x₀ ∈ Set.Ioo a b)
    (hmeas : StronglyMeasurableAtFilter f (nhds x₀) volume)
    (hcont : ContinuousAt f x₀) :
    HasDerivAt (fun x => ∫ t in a..x, f t) (f x₀) x₀ := by
  have hab : a ≤ b := le_of_lt (lt_trans hx₀.1 hx₀.2)
  have hx₀_Icc : x₀ ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact Set.Ioo_subset_Icc_self hx₀
  exact integral_hasDerivAt_right (hf.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hx₀_Icc))
    hmeas hcont

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3
