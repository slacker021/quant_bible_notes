import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.EuclideanBallsTopology

/-!
# Hypothesis-Sensitivity Checks for Euclidean Balls Topology

Verifies that the hypotheses `r > 0` (for nonemptiness of `openBall`), `r ≥ 0` (for
nonemptiness of `closedBall` and `sphereSet`), and `m ≥ 1` (for nonemptiness of `sphereSet`
and `exteriorSet`) are essential.
-/

namespace QuantBible.RealAnalysis1.Module7.Chapter1.EuclideanBallsTopology.Checks

open QuantBible.RealAnalysis1.Module7.Chapter1.EuclideanBallsTopology

/-- Dropping `r > 0` breaks `openBall_nonempty`: for `r = 0`, `B(a; 0) = ∅`. -/
theorem openBall_zero_empty {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) :
    ¬ (openBall a 0).Nonempty := by
  rintro ⟨x, hx⟩
  have h : dist a x < 0 := hx
  exact (not_lt_of_ge dist_nonneg) h

/-- Dropping `r ≥ 0` breaks `closedBall_nonempty`: for `r = -1`, `B̄(a; -1) = ∅`. -/
theorem closedBall_neg_empty {m : ℕ} (a : EuclideanSpace ℝ (Fin m)) :
    ¬ (closedBall a (-1)).Nonempty := by
  rintro ⟨x, hx⟩
  have h : dist a x ≤ -1 := hx
  linarith [dist_nonneg (x := a) (y := x)]

/-- Dropping `m ≥ 1` breaks `exteriorSet_nonempty`: in `ℝ^0`, `E(0; 1) = ∅`. -/
theorem exteriorSet_dim0_empty :
    ¬ (exteriorSet (0 : EuclideanSpace ℝ (Fin 0)) 1).Nonempty := by
  rintro ⟨x, hx⟩
  have hx0 : x = 0 := Subsingleton.elim x 0
  have h : (1 : ℝ) < dist (0 : EuclideanSpace ℝ (Fin 0)) x := hx
  simp [hx0] at h
  linarith

/-- Dropping `m ≥ 1` breaks `sphereSet_nonempty`: in `ℝ^0`, `S(0; 1) = ∅`. -/
theorem sphereSet_dim0_empty :
    ¬ (sphereSet (0 : EuclideanSpace ℝ (Fin 0)) 1).Nonempty := by
  rintro ⟨x, hx⟩
  have hx0 : x = 0 := Subsingleton.elim x 0
  have h : dist (0 : EuclideanSpace ℝ (Fin 0)) x = 1 := hx
  simp [hx0] at h

/-- Smoke test: `openBall_nonempty` cannot be applied with `r = 0` via `le_rfl`. -/
example (a : EuclideanSpace ℝ (Fin 1)) : (openBall a 0).Nonempty → False := by
  fail_if_success exact fun _ => openBall_nonempty a le_rfl
  exact openBall_zero_empty a

end QuantBible.RealAnalysis1.Module7.Chapter1.EuclideanBallsTopology.Checks
