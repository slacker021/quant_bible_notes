-- Zone 1: Targeted Imports
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ArithmeticPropertiesOfSeries

/-!
# Audit & Counterexample Check: ArithmeticPropertiesOfSeries
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

/--
Sensitivity counterexample: the divergent series `∑ 1` and `∑ (-1)` sum termwise to
the convergent series `∑ 0 = 0`, even though neither individual series converges.
-/
theorem divergent_series_sum_converges_counterexample :
    ∃ (x y : ℕ → ℝ),
      SeriesConvergesTo (fun n => x n + y n) 0 0 ∧
      (¬ ∃ X : ℝ, SeriesConvergesTo x 0 X) ∧
      (¬ ∃ Y : ℝ, SeriesConvergesTo y 0 Y) := by
  let x : ℕ → ℝ := fun _ => (1 : ℝ)
  let y : ℕ → ℝ := fun _ => (-1 : ℝ)
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro ε hε
    refine ⟨0, ?_⟩
    intro n _
    simpa [seriesPartialSum, x, y] using hε
  · rintro ⟨X, hX⟩
    rcases hX (1 / 2) (by norm_num) with ⟨N, hN⟩
    have h1 : |seriesPartialSum x 0 (N + 1) - X| < 1 / 2 := hN (N + 1) (by omega)
    have h2 : |seriesPartialSum x 0 (N + 2) - X| < 1 / 2 := hN (N + 2) (by omega)
    have hdiff : seriesPartialSum x 0 (N + 2) - seriesPartialSum x 0 (N + 1) = 1 := by
      simp [seriesPartialSum, x, Nat.card_Icc]
      norm_num
    have htri : |seriesPartialSum x 0 (N + 2) - seriesPartialSum x 0 (N + 1)| < 1 := by
      calc
        |seriesPartialSum x 0 (N + 2) - seriesPartialSum x 0 (N + 1)|
            = |(seriesPartialSum x 0 (N + 2) - X) - (seriesPartialSum x 0 (N + 1) - X)| := by ring_nf
        _ ≤ |seriesPartialSum x 0 (N + 2) - X| + |seriesPartialSum x 0 (N + 1) - X| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
        _ = 1 := by norm_num
    rw [hdiff] at htri
    norm_num at htri
  · rintro ⟨Y, hY⟩
    rcases hY (1 / 2) (by norm_num) with ⟨N, hN⟩
    have h1 : |seriesPartialSum y 0 (N + 1) - Y| < 1 / 2 := hN (N + 1) (by omega)
    have h2 : |seriesPartialSum y 0 (N + 2) - Y| < 1 / 2 := hN (N + 2) (by omega)
    have hdiff : seriesPartialSum y 0 (N + 2) - seriesPartialSum y 0 (N + 1) = -1 := by
      simp [seriesPartialSum, y, Nat.card_Icc]
      norm_num
    have htri : |seriesPartialSum y 0 (N + 2) - seriesPartialSum y 0 (N + 1)| < 1 := by
      calc
        |seriesPartialSum y 0 (N + 2) - seriesPartialSum y 0 (N + 1)|
            = |(seriesPartialSum y 0 (N + 2) - Y) - (seriesPartialSum y 0 (N + 1) - Y)| := by ring_nf
        _ ≤ |seriesPartialSum y 0 (N + 2) - Y| + |seriesPartialSum y 0 (N + 1) - Y| := abs_sub _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add h2 h1
        _ = 1 := by norm_num
    rw [hdiff] at htri
    norm_num at htri

/-- Smoke test: `series_add_converges` cannot be applied without convergence hypotheses. -/
example : True := by
  fail_if_success
    have : ∀ (x y : ℕ → ℝ) (k : ℕ) (X Y : ℝ), SeriesConvergesTo (fun n => x n + y n) k (X + Y) :=
      fun x y k X Y => series_add_converges x y k X Y
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.divergent_series_sum_converges_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divergent_series_sum_converges_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
