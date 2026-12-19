import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.AlternatingSeriesTest

/-!
# Audit File for `AlternatingSeriesTest.lean`
- Sensitivity counterexample: `y n = 1` is antitone and nonnegative, fails `y n → 0`,
  and its alternating partial sums `altPartialSum y` diverge (do not converge to any `s : ℝ`).
- `fail_if_success` smoke test rejecting a false convergence claim.
- Guarded axiom inspection.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/-- Sensitivity counterexample: for `y n = 1`, `y` is antitone and nonnegative,
yet `altPartialSum y` does not converge to any real limit. -/
theorem alternating_series_constant_one_diverges :
    ∃ y : ℕ → ℝ,
      Antitone y ∧
      (∀ n : ℕ, 0 ≤ y n) ∧
      ¬ Filter.Tendsto y Filter.atTop (nhds 0) ∧
      ¬ ∃ s : ℝ, Filter.Tendsto (altPartialSum y) Filter.atTop (nhds s) := by
  let y : ℕ → ℝ := fun _ => 1
  refine ⟨y, antitone_const, fun _ => by norm_num, ?_, ?_⟩
  · intro h
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h
    norm_num at h1
  · rintro ⟨s, hs⟩
    have heven : ∀ m : ℕ, altPartialSum y (2 * m) = 1 := by
      intro m
      induction m with
      | zero => simp [altPartialSum, y]
      | succ k ih =>
        have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
        simp only [altPartialSum, h1, Finset.sum_range_succ, y] at ih ⊢
        have hpow1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
          rw [pow_add, pow_mul]; norm_num
        have hpow2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
          rw [pow_add, hpow1]; norm_num
        rw [hpow1, hpow2]
        linarith
    have hodd : ∀ m : ℕ, altPartialSum y (2 * m + 1) = 0 := by
      intro m
      have h1 := heven m
      simp only [altPartialSum, Finset.sum_range_succ, y] at h1 ⊢
      have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by
        rw [pow_add, pow_mul]; norm_num
      rw [hpow]
      linarith
    have hs_even : Filter.Tendsto (fun m => altPartialSum y (2 * m)) Filter.atTop (nhds s) :=
      hs.comp (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
        (fun b => ⟨b, by omega⟩))
    have hs_odd : Filter.Tendsto (fun m => altPartialSum y (2 * m + 1)) Filter.atTop (nhds s) :=
      hs.comp (Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h => by omega)
        (fun b => ⟨b, by omega⟩))
    have hs_eq_1 : s = 1 := by
      have : (fun m => altPartialSum y (2 * m)) = (fun _ => (1 : ℝ)) := funext heven
      rw [this] at hs_even
      exact tendsto_nhds_unique hs_even tendsto_const_nhds
    have hs_eq_0 : s = 0 := by
      have : (fun m => altPartialSum y (2 * m + 1)) = (fun _ => (0 : ℝ)) := funext hodd
      rw [this] at hs_odd
      exact tendsto_nhds_unique hs_odd tendsto_const_nhds
    linarith

/-- Smoke test: `altPartialSum (fun _ => 1)` does not converge to `0`. -/
example : True := by
  fail_if_success
    have : Filter.Tendsto (altPartialSum (fun _ => 1)) Filter.atTop (nhds 0) :=
      (alternating_series_test (fun _ => 1) antitone_const (fun _ => by norm_num) (by simp)).choose_spec.1
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.alternating_series_constant_one_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alternating_series_constant_one_diverges

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
