import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.InverseCircularDerivatives

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.InverseCircularDerivatives
# Markdown Proof: [[Proof of Derivatives of the Inverse Circular Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping the interior domain condition `x ∈ (-1, 1)` for `arcsin`
-- fails at the boundary point `x = 1`, where `1 / √(1 - 1²) = 0` in Lean's junk division,
-- yet `arcsin` is not differentiable at `1` (its left secant slope diverges).
/--
At `x = 1` (outside `(-1, 1)`), the formula `1 / √(1 - x²)` evaluates to `0`,
but `Real.arcsin` does not have derivative `0` at `1`.
-/
lemma arcsin_boundary_sensitivity_counterexample :
    ∃ x : ℝ,
      x ∉ Set.Ioo (-1 : ℝ) 1 ∧
      ¬ HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := by
  refine ⟨1, by simp, ?_⟩
  intro h
  have h_zero : (1 / Real.sqrt (1 - (1 : ℝ) ^ 2)) = 0 := by norm_num
  rw [h_zero] at h
  have h_comp : HasDerivAt (fun y => Real.sin (Real.arcsin y)) (Real.cos (Real.arcsin 1) * 0) 1 :=
    (Real.hasDerivAt_sin (Real.arcsin 1)).comp 1 h
  have h_comp_w : HasDerivWithinAt (fun y => Real.sin (Real.arcsin y)) 0 (Set.Icc (-1 : ℝ) 1) 1 := by
    simpa using h_comp.hasDerivWithinAt
  have h_eq : Set.EqOn (fun y => Real.sin (Real.arcsin y)) id (Set.Icc (-1 : ℝ) 1) :=
    fun y hy => Real.sin_arcsin hy.1 hy.2
  have h_id_w : HasDerivWithinAt id 0 (Set.Icc (-1 : ℝ) 1) 1 :=
    h_comp_w.congr (fun y hy => (h_eq hy).symm) ((Real.sin_arcsin (by norm_num : (-1 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 1)).symm)
  have h_id_1 : HasDerivWithinAt id 1 (Set.Icc (-1 : ℝ) 1) 1 :=
    (hasDerivAt_id (1 : ℝ)).hasDerivWithinAt
  have h_uniq : UniqueDiffWithinAt ℝ (Set.Icc (-1 : ℝ) 1) 1 :=
    uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) 1 (by norm_num)
  have h_contr : (0 : ℝ) = 1 :=
    (h_id_w.derivWithin h_uniq).symm.trans (h_id_1.derivWithin h_uniq)
  norm_num at h_contr

-- Audit 2: Lightweight Poison-Pill Smoke Test
example (x : ℝ) (hx : x ∈ Set.Ioo (-1 : ℝ) 1) : True := by
  have _ : x ∈ Set.Ioo (-1 : ℝ) 1 := hx
  fail_if_success
    (have _ : ¬ HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := by tauto)
  fail_if_success
    (have _ : ¬ HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.arcsin_boundary_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arcsin_boundary_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
