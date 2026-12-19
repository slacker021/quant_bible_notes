import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.NonNegativeSeriesConvergence

/-!
# Audit Check: NonNegativeSeriesConvergence
- Sensitivity counterexample: the constant series `a n = 1` has non-negative terms and
  unbounded partial sums `s_n = n`, hence diverges.
- Smoke test: `fail_if_success` confirms the constant series is not bounded above.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/-- The constant series `a n = 1` has partial sums `partialSum (fun _ => 1) n = n`. -/
lemma partialSum_const_one (n : ℕ) :
    partialSum (fun _ => (1 : ℝ)) n = n := by
  unfold partialSum
  simp

/-- Sensitivity counterexample: `a n = 1` satisfies `a n ≥ 0`, has unbounded partial sums,
and therefore diverges by `non_negative_series_convergence`. -/
lemma const_one_series_diverges :
    (∀ n : ℕ, 0 ≤ (1 : ℝ)) ∧
    ¬ BddAbove (Set.range (partialSum (fun _ => (1 : ℝ)))) ∧
    ¬ ∃ s : ℝ, Filter.Tendsto (partialSum (fun _ => (1 : ℝ))) Filter.atTop (nhds s) := by
  have h_nonneg : ∀ n : ℕ, 0 ≤ (1 : ℝ) := fun _ => by norm_num
  have h_not_bdd : ¬ BddAbove (Set.range (partialSum (fun _ => (1 : ℝ)))) := by
    rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have h_le : partialSum (fun _ => (1 : ℝ)) n ≤ M := hM ⟨n, rfl⟩
    rw [partialSum_const_one] at h_le
    linarith
  have h_div : ¬ ∃ s : ℝ, Filter.Tendsto (partialSum (fun _ => (1 : ℝ))) Filter.atTop (nhds s) := by
    intro h_conv
    exact h_not_bdd ((non_negative_series_convergence (fun _ => (1 : ℝ)) h_nonneg).mp h_conv)
  exact ⟨h_nonneg, h_not_bdd, h_div⟩

/-- Smoke test: attempting to assert `a n = 1` has bounded partial sums fails. -/
example : ¬ BddAbove (Set.range (partialSum (fun _ => (1 : ℝ)))) := by
  fail_if_success exact ⟨0, fun _ _ => by norm_num⟩
  exact const_one_series_diverges.2.1

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.const_one_series_diverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms const_one_series_diverges

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
