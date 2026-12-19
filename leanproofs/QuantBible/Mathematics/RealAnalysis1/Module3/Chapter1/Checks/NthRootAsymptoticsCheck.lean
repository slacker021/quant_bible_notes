-- Zone 1: Targeted Imports
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.NthRootAsymptotics

/-!
# Audit & Sensitivity Check: NthRootAsymptotics
Verifies the hypothesis `a > 0` in `tendsto_rpow_inv_nat_const` is sharp:
when `a = 0`, `0^(1/n) = 0` for all `n ≥ 1`, so `lim_{n→∞} 0^(1/n) = 0 ≠ 1`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/-- Sensitivity counterexample: at `a = 0`, the sequence `n ↦ 0^(1/n)` is eventually `0`,
hence converges to `0`. -/
theorem zero_rpow_inv_nat_tendsto_zero :
    Filter.Tendsto (fun n : ℕ => (0 : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
  have h : (fun n : ℕ => (0 : ℝ) ^ ((n : ℝ)⁻¹)) =ᶠ[Filter.atTop] fun _ => (0 : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hpos : ((n : ℝ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast (by omega : n ≠ 0))
    exact Real.zero_rpow hpos
  exact tendsto_const_nhds.congr' h.symm

/-- Therefore `a = 0` cannot satisfy the conclusion of `tendsto_rpow_inv_nat_const`. -/
theorem zero_rpow_inv_nat_not_tendsto_one :
    ¬ Filter.Tendsto (fun n : ℕ => (0 : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  intro h1
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique zero_rpow_inv_nat_tendsto_zero h1
  norm_num at h01

/-- Smoke test: dropping `a > 0` fails when attempting to invoke `tendsto_rpow_inv_nat_const` at `a = 0`. -/
example : ¬ Filter.Tendsto (fun n : ℕ => (0 : ℝ) ^ ((n : ℝ)⁻¹)) Filter.atTop (nhds 1) := by
  fail_if_success exact tendsto_rpow_inv_nat_const (a := 0) (by norm_num)
  exact zero_rpow_inv_nat_not_tendsto_one

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.zero_rpow_inv_nat_not_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_rpow_inv_nat_not_tendsto_one

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
