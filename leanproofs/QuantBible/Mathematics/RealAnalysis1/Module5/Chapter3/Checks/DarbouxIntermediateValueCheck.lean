import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.DarbouxIntermediateValue

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.DarbouxIntermediateValue
# Markdown Proof: [[Proof of Darboux's Intermediate-Value Theorem for Derivatives]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the differentiability premise on `[a, b]` (taking `f x = |x|` on `[-1, 1]`
-- and `c = 0`), where `deriv f (-1) = -1 < 0 < 1 = deriv f 1`, yet `deriv f ξ ≠ 0`
-- for every `ξ ∈ (-1, 1)` (Wait: `deriv abs 0 = 0` by junk value in Lean!).
-- Instead, take `c = 1 / 2`: for `ξ < 0`, `deriv abs ξ = -1`; for `ξ = 0`, `deriv abs 0 = 0`;
-- for `ξ > 0`, `deriv abs ξ = 1`. So `deriv abs ξ ≠ 1 / 2` for every `ξ ∈ (-1, 1)`!
/--
Demonstrates that removing the differentiability premise on `[a, b]` allows the
conclusion of `darboux_intermediate_value` to fail on `[-1, 1]` with `f x = |x|` and `c = 1 / 2`.
-/
lemma darboux_intermediate_value_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b c : ℝ),
      a < b ∧
      ((deriv f a < c ∧ c < deriv f b) ∨ (deriv f b < c ∧ c < deriv f a)) ∧
      ¬ (∃ ξ ∈ Set.Ioo a b, deriv f ξ = c) := by
  refine ⟨abs, -1, 1, (1 / 2 : ℝ), by norm_num, Or.inl ?_, ?_⟩
  · have hda : deriv (abs : ℝ → ℝ) (-1) = -1 := by
      have hev : (abs : ℝ → ℝ) =ᶠ[nhds (-1)] fun x => -x := by
        filter_upwards [gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
        exact abs_of_neg hx
      rw [hev.deriv_eq, deriv_neg]
    have hdb : deriv (abs : ℝ → ℝ) 1 = 1 := by
      have hev : (abs : ℝ → ℝ) =ᶠ[nhds 1] fun x => x := by
        filter_upwards [lt_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
        exact abs_of_pos hx
      rw [hev.deriv_eq]
      simp
    rw [hda, hdb]
    constructor <;> norm_num
  · rintro ⟨ξ, _, hξ⟩
    rcases lt_trichotomy ξ 0 with hlt | heq | hgt
    · have hev : (abs : ℝ → ℝ) =ᶠ[nhds ξ] fun x => -x := by
        filter_upwards [gt_mem_nhds hlt] with x hx
        exact abs_of_neg hx
      rw [hev.deriv_eq, deriv_neg] at hξ
      norm_num at hξ
    · subst heq
      have h0 : deriv (abs : ℝ → ℝ) 0 = 0 := by
        have hnd : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
          intro hd
          have hR : Filter.Tendsto (fun t : ℝ => t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (abs : ℝ → ℝ) 0)) :=
            hd.hasDerivAt.tendsto_slope_zero_right
          have hL : Filter.Tendsto (fun t : ℝ => t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|))
              (nhdsWithin 0 (Set.Iio 0)) (nhds (deriv (abs : ℝ → ℝ) 0)) :=
            hd.hasDerivAt.tendsto_slope_zero_left
          have hR1 : Filter.Tendsto (fun t : ℝ => t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 : ℝ)) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            have ht' : 0 < t := ht
            simp [abs_of_pos ht', ne_of_gt ht']
          have hLm1 : Filter.Tendsto (fun t : ℝ => t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|))
              (nhdsWithin 0 (Set.Iio 0)) (nhds (-1 : ℝ)) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with t ht
            have ht' : t < 0 := ht
            simp [abs_of_neg ht', ne_of_lt ht']
          have e1 : deriv (abs : ℝ → ℝ) 0 = 1 := tendsto_nhds_unique hR hR1
          have e2 : deriv (abs : ℝ → ℝ) 0 = -1 := tendsto_nhds_unique hL hLm1
          linarith
        exact deriv_zero_of_not_differentiableAt hnd
      rw [h0] at hξ
      norm_num at hξ
    · have hev : (abs : ℝ → ℝ) =ᶠ[nhds ξ] fun x => x := by
        filter_upwards [lt_mem_nhds hgt] with x hx
        exact abs_of_pos hx
      rw [hev.deriv_eq] at hξ
      simp at hξ

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b c : ℝ)
    (hab : a < b)
    (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hc : (deriv f a < c ∧ c < deriv f b) ∨ (deriv f b < c ∧ c < deriv f a)) : True := by
  have _ : a < b ∧ (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x) ∧
      ((deriv f a < c ∧ c < deriv f b) ∨ (deriv f b < c ∧ c < deriv f a)) :=
    ⟨hab, hdiff, hc⟩
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo a b, deriv f ξ = c) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Ioo a b, deriv f ξ = c) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.darboux_intermediate_value_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_intermediate_value_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
