import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.ClosedSetsLimitPointsClosure

/-!
# Verification Checks for ClosedSetsLimitPointsClosure

Hypothesis-sensitivity counterexample and smoke test for the characterization
of closed sets via limit points and closure in `ℝ^m`.
-/

open Set Metric Topology
open QuantBible.RealAnalysis1.Module7.Chapter1

namespace QuantBible.RealAnalysis1.Module7.Chapter1.Checks

/--
Hypothesis-sensitivity counterexample:
Without `F = F ∪ derivedSet F`, a set in `ℝ^1` need not be closed.
Specifically, the open unit ball `B(0; 1)` in `ℝ^1` is not closed and strictly misses
its limit point `1` (so `F ≠ F ∪ derivedSet F`).
-/
theorem openBall_not_closed_and_ne_closure :
    let F : Set (EuclideanSpace ℝ (Fin 1)) := ball 0 1
    ¬ IsClosed F ∧ F ≠ F ∪ derivedSet F := by
  intro F
  have hnot_closed : ¬ IsClosed F := by
    intro hcl
    have hmem : (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => (1 : ℝ)) ∈ closure F := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let δ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      let y : EuclideanSpace ℝ (Fin 1) := (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => 1 - δ)
      refine ⟨y, ?_, ?_⟩
      · simp [F, y, mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
        rw [Real.sqrt_sq (le_of_lt (sub_pos.mpr hδ_lt_one))]
        linarith
      · simp [y, dist_eq_norm, EuclideanSpace.norm_eq]
        rw [Real.sqrt_sq (le_of_lt hδ_pos)]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have h1_in_F : (WithLp.equiv 2 (Fin 1 → ℝ)).symm (fun _ => (1 : ℝ)) ∈ F := by
      rw [← hcl.closure_eq]
      exact hmem
    simp [F, mem_ball, dist_zero_right, EuclideanSpace.norm_eq] at h1_in_F
  refine ⟨hnot_closed, ?_⟩
  intro heq
  exact hnot_closed ((isClosed_iff_eq_union_derivedSet F).mpr heq)

/-- Smoke test: `ball 0 1` in `ℝ^1` cannot be proved equal to `F ∪ derivedSet F` by `rfl`. -/
example : True := by
  fail_if_success
    have _h : (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) =
        ball 0 1 ∪ derivedSet (ball 0 1) := rfl
  trivial

end QuantBible.RealAnalysis1.Module7.Chapter1.Checks
