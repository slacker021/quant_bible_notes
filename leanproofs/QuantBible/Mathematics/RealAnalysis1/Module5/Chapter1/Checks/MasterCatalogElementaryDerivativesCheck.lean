import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.MasterCatalogElementaryDerivatives

/-!
# Audit File for: MasterCatalogElementaryDerivatives
# Markdown Proof: [[Proof of the Master Catalog of Elementary Derivatives]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the strict positivity premise `0 < x` in `hasDerivAt_general_power` and exhibits
-- a concrete exponent `α = 1/2` at `x = 0` where `HasDerivAt` fails (square root is not
-- differentiable at 0).
/--
Demonstrates that removing the strict positivity premise `0 < x` from
`hasDerivAt_general_power` admits a concrete model (`α = 1 / 2`, `x = 0`) where the
derivative formula `α * x ^ (α - 1)` fails to hold.
-/
lemma general_power_sensitivity_counterexample :
    ∃ (α x : ℝ), ¬ (0 < x) ∧ ¬ HasDerivAt (fun t : ℝ => t ^ α) (α * x ^ (α - 1)) x := by
  refine ⟨1 / 2, 0, by norm_num, ?_⟩
  intro h_deriv
  have h_val : (1 / 2 : ℝ) * (0 : ℝ) ^ ((1 : ℝ) / 2 - 1) = 0 := by
    rw [Real.zero_rpow (by norm_num)]
    ring
  rw [h_val] at h_deriv
  have h_tendsto := hasDerivAt_iff_tendsto_slope_zero.mp h_deriv
  have h_ev :
      ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
        |t⁻¹ * ((0 + t) ^ ((1 : ℝ) / 2) - (0 : ℝ) ^ ((1 : ℝ) / 2))| < 1 := by
    have := h_tendsto.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1))
    filter_upwards [this] with t ht
    simpa [Metric.mem_ball, Real.dist_eq, smul_eq_mul] using ht
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
  let t : ℝ := min (δ / 2) (1 / 4)
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (by norm_num)
  have ht_lt_δ : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have ht_ne : t ∈ ({0} : Set ℝ)ᶜ := ne_of_gt ht_pos
  have h_bound := hδ ht_lt_δ ht_ne
  rw [zero_add, Real.zero_rpow (by norm_num), sub_zero] at h_bound
  have ht_le_quarter : t ≤ 1 / 4 := min_le_right _ _
  have h_rpow_sqrt : t ^ ((1 : ℝ) / 2) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
  rw [h_rpow_sqrt] at h_bound
  have h_sqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have h_abs_eq : |t⁻¹ * Real.sqrt t| = (Real.sqrt t)⁻¹ := by
    rw [abs_of_pos (mul_pos (inv_pos.mpr ht_pos) h_sqrt_pos)]
    field_simp [ne_of_gt ht_pos, ne_of_gt h_sqrt_pos]
    exact Real.sq_sqrt (le_of_lt ht_pos)
  rw [h_abs_eq] at h_bound
  have h_sqrt_lt : Real.sqrt t < 1 := by
    calc
      Real.sqrt t ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt ht_le_quarter
      _ = 1 / 2 := by
        rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ < 1 := by norm_num
  have h_inv_gt : 1 < (Real.sqrt t)⁻¹ := one_lt_inv₀ h_sqrt_pos |>.mpr h_sqrt_lt
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example (α x : ℝ) (hx : 0 < x) : True := by
  have _ : 0 < x := hx
  have _ := (α, x)
  fail_if_success
    (have _ : ¬ HasDerivAt (fun t : ℝ => t ^ α) (α * x ^ (α - 1)) x := by aesop)
  fail_if_success
    (have _ : ¬ HasDerivAt (fun t : ℝ => t ^ α) (α * x ^ (α - 1)) x := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.general_power_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_power_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks
