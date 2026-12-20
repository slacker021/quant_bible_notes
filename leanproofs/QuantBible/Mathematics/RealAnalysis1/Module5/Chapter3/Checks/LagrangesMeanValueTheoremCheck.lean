import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.LagrangesMeanValueTheorem

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.LagrangesMeanValueTheorem
# Markdown Proof: [[Proof of Lagrange's Finite-Increment Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the differentiability premise `hdiff : DifferentiableOn ℝ f (Set.Ioo a b)` and exhibits
-- `f x = |x|` on `[-1, 2]`, where the secant slope is `(2 - 1) / (2 - (-1)) = 1 / 3`,
-- while `deriv (fun x => |x|) c` only takes values `-1`, `0`, or `1`.
/--
Demonstrates that removing the open-interval differentiability premise admits the concrete
continuous function `f x = |x|` on `[-1, 2]` for which no `c ∈ (-1, 2)` satisfies
`deriv f c = (f 2 - f (-1)) / (2 - (-1))`.
-/
lemma lagranges_mean_value_theorem_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      ¬ ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) := by
  refine ⟨fun x => |x|, -1, 2, by norm_num, continuous_abs.continuousOn, ?_⟩
  rintro ⟨c, _, hc⟩
  have hslope : (|(2 : ℝ)| - |(-1 : ℝ)|) / (2 - (-1)) = (1 : ℝ) / 3 := by norm_num
  rw [hslope] at hc
  rcases lt_trichotomy c 0 with hneg | hzero | hpos
  · have hd : HasDerivAt (fun x : ℝ => |x|) (-1) c := by
      have h_eq : (fun x : ℝ => |x|) =ᶠ[nhds c] (fun x : ℝ => -x) := by
        filter_upwards [gt_mem_nhds hneg] with x hx
        exact abs_of_neg hx
      exact (hasDerivAt_neg c).congr_of_eventuallyEq h_eq
    rw [hd.deriv] at hc
    norm_num at hc
  · subst hzero
    have hnot : ¬ DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
      intro hd
      have hR : HasDerivWithinAt (fun x : ℝ => |x|) 1 (Set.Ici 0) 0 := by
        have h_eq : Set.EqOn (fun x : ℝ => |x|) (fun x : ℝ => x) (Set.Ici 0) :=
          fun x hx => abs_of_nonneg hx
        exact (hasDerivWithinAt_id 0 (Set.Ici 0)).congr h_eq (by simp)
      have hL : HasDerivWithinAt (fun x : ℝ => |x|) (-1) (Set.Iic 0) 0 := by
        have h_eq : Set.EqOn (fun x : ℝ => |x|) (fun x : ℝ => -x) (Set.Iic 0) :=
          fun x hx => abs_of_nonpos hx
        exact (hasDerivWithinAt_id 0 (Set.Iic 0)).neg.congr h_eq (by simp)
      have h1 : deriv (fun x : ℝ => |x|) 0 = 1 :=
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
          (hR.derivWithin (uniqueDiffWithinAt_Ici 0))
      have h2 : deriv (fun x : ℝ => |x|) 0 = -1 :=
        (hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
          (hL.derivWithin (uniqueDiffWithinAt_Iic 0))
      linarith
    rw [deriv_zero_of_not_differentiableAt hnot] at hc
    norm_num at hc
  · have hd : HasDerivAt (fun x : ℝ => |x|) 1 c := by
      have h_eq : (fun x : ℝ => |x|) =ᶠ[nhds c] (fun x : ℝ => x) := by
        filter_upwards [lt_mem_nhds hpos] with x hx
        exact abs_of_pos hx
      exact (hasDerivAt_id c).congr_of_eventuallyEq h_eq
    rw [hd.deriv] at hc
    norm_num at hc

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b : ℝ)
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) : True := by
  have _ : a < b ∧ ContinuousOn f (Set.Icc a b) ∧ DifferentiableOn ℝ f (Set.Ioo a b) :=
    ⟨hab, hcont, hdiff⟩
  fail_if_success
    (have _ : ¬ ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) := by aesop)
  fail_if_success
    (have _ : ¬ ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.lagranges_mean_value_theorem_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lagranges_mean_value_theorem_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
