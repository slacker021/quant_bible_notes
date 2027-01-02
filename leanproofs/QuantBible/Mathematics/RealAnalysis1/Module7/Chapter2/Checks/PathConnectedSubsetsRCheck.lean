import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.PathConnectedSubsetsR

/-!
# Checks for Characterization of Path-Connected Subsets of `ℝ` as Intervals

Hypothesis-sensitivity counterexamples and `fail_if_success` smoke tests verifying that
neither non-emptiness nor order-connectedness can be dropped.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Hypothesis-sensitivity counterexample: the two-point set `{0, 2} ⊆ ℝ` is non-empty
but not order-connected (it omits `1`), hence not path-connected. -/
theorem two_point_set_not_pathConnected :
    ¬ IsPathConnected ({(0 : ℝ), 2} : Set ℝ) := by
  intro h
  have hord : ({(0 : ℝ), 2} : Set ℝ).OrdConnected :=
    ((isPathConnected_iff_nonempty_ordConnected _).mp h).2
  have h1 : (1 : ℝ) ∈ ({(0 : ℝ), 2} : Set ℝ) :=
    hord.out (show (0 : ℝ) ∈ _ by simp) (show (2 : ℝ) ∈ _ by simp)
      ⟨by norm_num, by norm_num⟩
  norm_num at h1

/-- Hypothesis-sensitivity counterexample: the empty set `∅ ⊆ ℝ` is order-connected
but empty, hence not path-connected. -/
theorem empty_not_pathConnected :
    ¬ IsPathConnected (∅ : Set ℝ) := by
  intro h
  have hne : (∅ : Set ℝ).Nonempty :=
    ((isPathConnected_iff_nonempty_ordConnected _).mp h).1
  exact Set.not_nonempty_empty hne

example : ¬ IsPathConnected ({(0 : ℝ), 2} : Set ℝ) := by
  fail_if_success
    exact (isPathConnected_iff_nonempty_ordConnected _).mpr ⟨⟨0, by simp⟩, inferInstance⟩
  exact two_point_set_not_pathConnected

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
