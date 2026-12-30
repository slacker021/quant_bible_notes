import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.FirstMeanValueTheorem

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.FirstMeanValueTheorem
# Markdown Proof: [[Proof of the First Mean-Value Theorem for Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the continuity premise `h_cont` from `first_mean_value_theorem_continuous_form`
-- and exhibits a bounded step function on `[0, 1]` whose integral equals `1/2`, a value
-- never attained by `f ξ * (1 - 0)`.
/--
Demonstrates that removing the continuity hypothesis permits a bounded, interval-integrable
function on `[0, 1]` taking only values `0` and `1` whose integral equals `1/2`, so no
`ξ ∈ [0, 1]` satisfies `∫ x in 0..1, f x = f ξ * (1 - 0)`.
-/
lemma first_mean_value_theorem_continuous_form_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ¬ (∃ ξ ∈ Icc a b, ∫ x in a..b, f x = f ξ * (b - a)) := by
  let f : ℝ → ℝ := fun x => if x < (1 / 2 : ℝ) then 0 else 1
  refine ⟨f, 0, 1, by norm_num, ?_⟩
  have h_ae_left : ∀ᵐ x ∂volume, x ∈ uIoc (0 : ℝ) (1 / 2) → f x = 0 := by
    have h_ne : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [h_ne] with x hne hx
    simp only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_Ioc] at hx
    exact if_pos (lt_of_le_of_ne hx.2 hne)
  have h_ae_right : ∀ᵐ x ∂volume, x ∈ uIoc (1 / 2 : ℝ) 1 → f x = 1 := by
    filter_upwards with x hx
    simp only [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), mem_Ioc] at hx
    exact if_neg (not_lt.mpr (le_of_lt hx.1))
  have h_int_left : ∫ x in (0 : ℝ)..(1 / 2), f x = 0 := by
    calc
      ∫ x in (0 : ℝ)..(1 / 2), f x = ∫ _ in (0 : ℝ)..(1 / 2), (0 : ℝ) :=
        intervalIntegral.integral_congr_ae h_ae_left
      _ = 0 := intervalIntegral.integral_zero
  have h_int_right : ∫ x in (1 / 2 : ℝ)..1, f x = 1 / 2 := by
    calc
      ∫ x in (1 / 2 : ℝ)..1, f x = ∫ _ in (1 / 2 : ℝ)..1, (1 : ℝ) :=
        intervalIntegral.integral_congr_ae h_ae_right
      _ = 1 / 2 := by simp [intervalIntegral.integral_const]; norm_num
  have h_int_f_left : IntervalIntegrable f volume 0 (1 / 2) := by
    have h_const : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 (1 / 2) :=
      intervalIntegrable_const
    exact h_const.congr_ae (by
      have h_ne : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ) := by
        rw [ae_iff]
        simp
      have h_ne' : ∀ᵐ x ∂volume.restrict (uIoc (0 : ℝ) (1 / 2)), x ≠ (1 / 2 : ℝ) :=
        ae_restrict_of_ae h_ne
      filter_upwards [ae_restrict_mem measurableSet_uIoc, h_ne'] with x hx hne
      simp only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2), mem_Ioc] at hx
      exact (if_pos (lt_of_le_of_ne hx.2 hne)).symm)
  have h_int_f_right : IntervalIntegrable f volume (1 / 2) 1 := by
    have h_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume (1 / 2) 1 :=
      intervalIntegrable_const
    exact h_const.congr_ae (by
      refine (ae_restrict_mem measurableSet_uIoc).mono fun x hx => ?_
      exact (if_neg (not_lt.mpr (le_of_lt (by
        simp only [uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1), mem_Ioc] at hx
        exact hx.1)))).symm)
  have h_total : ∫ x in (0 : ℝ)..1, f x = 1 / 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h_int_f_left h_int_f_right,
      h_int_left, h_int_right, zero_add]
  rintro ⟨ξ, _hξ, h_eq⟩
  rw [h_total] at h_eq
  by_cases hlt : ξ < 1 / 2
  · have : f ξ = 0 := if_pos hlt
    rw [this] at h_eq
    norm_num at h_eq
  · have : f ξ = 1 := if_neg hlt
    rw [this] at h_eq
    norm_num at h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Icc a b)) : True := by
  have _ := And.intro h_order h_cont
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Icc a b, ∫ x in a..b, f x = f ξ * (b - a)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Icc a b, ∫ x in a..b, f x = f ξ * (b - a)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks.first_mean_value_theorem_continuous_form_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_mean_value_theorem_continuous_form_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks
