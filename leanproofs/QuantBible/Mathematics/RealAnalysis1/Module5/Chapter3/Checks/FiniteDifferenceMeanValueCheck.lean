import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.FiniteDifferenceMeanValue

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.FiniteDifferenceMeanValue
# Markdown Proof: [[Proof of the Finite Difference Mean Value Representation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the differentiability premise `hdiff` and exhibits `f x = |x|` with `n = 1`, `x₀ = -1`,
-- `h = 3`. Then `fwdDiff 1 f (-1) 3 = |2| - |-1| = 1`, while `deriv (fun x => |x|) ξ * 3`
-- only takes values `-3`, `0`, or `3`.
/--
Demonstrates that removing the open-interval differentiability premise admits the concrete
continuous function `f x = |x|` with `n = 1`, `x₀ = -1`, `h = 3` for which no `ξ ∈ (-1, 2)`
satisfies `fwdDiff 1 f (-1) 3 = iteratedDeriv 1 f ξ * 3 ^ 1`.
-/
lemma finite_difference_mean_value_sensitivity_counterexample :
    ∃ (n : ℕ) (f : ℝ → ℝ) (x₀ h : ℝ),
      1 ≤ n ∧
      h ≠ 0 ∧
      (∀ k < n, ContinuousOn (iteratedDeriv k f)
        (Set.Icc (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h)))) ∧
      ¬ ∃ ξ ∈ Set.Ioo (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h)),
          fwdDiff n f x₀ h = iteratedDeriv n f ξ * h ^ n := by
  refine ⟨1, fun x => |x|, -1, 3, by omega, by norm_num, ?_, ?_⟩
  · intro k hk
    match k with
    | 0 => simpa using continuous_abs.continuousOn
    | k + 1 => omega
  · rintro ⟨ξ, _, hξ⟩
    rw [iteratedDeriv_one, pow_one] at hξ
    have hdiff_val : fwdDiff 1 (fun x : ℝ => |x|) (-1) 3 = 1 := by
      simp [fwdDiff, Finset.sum_range_succ]
      norm_num
    rw [hdiff_val] at hξ
    rcases lt_trichotomy ξ 0 with hneg | hzero | hpos
    · have hd : HasDerivAt (fun x : ℝ => |x|) (-1) ξ := by
        have h_eq : (fun x : ℝ => |x|) =ᶠ[nhds ξ] (fun x : ℝ => -x) := by
          filter_upwards [gt_mem_nhds hneg] with x hx
          exact abs_of_neg hx
        exact (hasDerivAt_neg ξ).congr_of_eventuallyEq h_eq
      rw [hd.deriv] at hξ
      norm_num at hξ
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
      rw [deriv_zero_of_not_differentiableAt hnot] at hξ
      norm_num at hξ
    · have hd : HasDerivAt (fun x : ℝ => |x|) 1 ξ := by
        have h_eq : (fun x : ℝ => |x|) =ᶠ[nhds ξ] (fun x : ℝ => x) := by
          filter_upwards [lt_mem_nhds hpos] with x hx
          exact abs_of_pos hx
        exact (hasDerivAt_id ξ).congr_of_eventuallyEq h_eq
      rw [hd.deriv] at hξ
      norm_num at hξ

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (n : ℕ) (hn : 1 ≤ n)
    (f : ℝ → ℝ) (x₀ h : ℝ) (hh : h ≠ 0)
    (hcont : ∀ k < n, ContinuousOn (iteratedDeriv k f)
      (Set.Icc (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h))))
    (hdiff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f)
      (Set.Ioo (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h)))) : True := by
  have _ : 1 ≤ n ∧ h ≠ 0 := ⟨hn, hh⟩
  have _ := hcont
  have _ := hdiff
  fail_if_success
    (have _ : ¬ ∃ ξ ∈ Set.Ioo (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h)),
      fwdDiff n f x₀ h = iteratedDeriv n f ξ * h ^ n := by contradiction)
  fail_if_success
    (have _ : ¬ ∃ ξ ∈ Set.Ioo (min x₀ (x₀ + (n : ℝ) * h)) (max x₀ (x₀ + (n : ℝ) * h)),
      fwdDiff n f x₀ h = iteratedDeriv n f ξ * h ^ n := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.finite_difference_mean_value_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_difference_mean_value_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
