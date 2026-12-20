import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.HyperbolicDerivatives

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.HyperbolicDerivatives
# Markdown Proof: [[Proof of Derivatives of the Six Hyperbolic Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the premise `hx : x ≠ 0` from `hasDerivAt_csch`: at `x = 0`, `csch` is not continuous
-- (since `csch 0 = 0` while `csch x → +∞` as `x → 0⁺`), so it is not differentiable at `0`.
/--
Demonstrates that removing `x ≠ 0` from `hasDerivAt_csch` admits `x = 0`,
where `csch` fails to be differentiable.
-/
lemma csch_derivative_sensitivity_counterexample :
    ∃ x : ℝ, ¬ HasDerivAt csch (-csch x * coth x) x := by
  refine ⟨0, ?_⟩
  intro h_deriv
  have h_cont : ContinuousAt csch 0 := h_deriv.continuousAt
  have h_tendsto : Filter.Tendsto csch (nhds 0) (nhds (csch 0)) := h_cont.tendsto
  have h_csch0 : csch 0 = 0 := by
    unfold csch
    simp
  rw [h_csch0] at h_tendsto
  have h_sinh_cont : ContinuousAt Real.sinh 0 := (Real.hasDerivAt_sinh 0).continuousAt
  rw [Metric.tendsto_nhds] at h_tendsto
  have h_ev := h_tendsto 1 (by norm_num)
  rw [Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ, hδ_pos, hδ⟩ := h_ev
  rw [Metric.continuousAt_iff] at h_sinh_cont
  obtain ⟨ε, hε_pos, hε⟩ := h_sinh_cont (1 / 2) (by norm_num)
  let x : ℝ := min (δ / 2) (ε / 2)
  have hx_pos : 0 < x := lt_min (half_pos hδ_pos) (half_pos hε_pos)
  have hx_δ : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
  have hx_ε : dist x 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)
  have h_csch_lt : dist (csch x) 0 < 1 := hδ hx_δ
  have h_sinh_lt : dist (Real.sinh x) (Real.sinh 0) < 1 / 2 := hε hx_ε
  have h_sinh_pos : 0 < Real.sinh x := by
    rwa [Real.sinh_pos_iff]
  rw [Real.sinh_zero, Real.dist_eq, sub_zero, abs_of_pos h_sinh_pos] at h_sinh_lt
  rw [Real.dist_eq, sub_zero] at h_csch_lt
  have h_csch_pos : 0 < csch x := by
    unfold csch
    exact div_pos one_pos h_sinh_pos
  rw [abs_of_pos h_csch_pos] at h_csch_lt
  have h_ge : (2 : ℝ) ≤ csch x := by
    unfold csch
    rw [le_div_iff₀ h_sinh_pos]
    linarith
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (x : ℝ) (hx : x ≠ 0) : True := by
  have _ : x ≠ 0 := hx
  fail_if_success
    (have _ : ¬ HasDerivAt csch (-csch x * coth x) x := by
      aesop)
  fail_if_success
    (have _ : ¬ HasDerivAt csch (-csch x * coth x) x := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.csch_derivative_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms csch_derivative_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
