import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.OpenClosedSetFamilies

namespace QuantBible.RealAnalysis1.Module7.Chapter1.Checks

open QuantBible.RealAnalysis1.Module7.Chapter1

/-- Counterexample showing Proposition 2 does NOT extend to countable intersections:
`⋂ n : ℕ, (-1/(n+1), 1/(n+1)) = {0}` in `ℝ`, which is not open. -/
theorem countable_inter_open_not_open :
    ¬ IsOpen (⋂ n : ℕ, Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) := by
  intro hopen
  have hmem : (0 : ℝ) ∈ ⋂ n : ℕ, Set.Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) := by
    refine Set.mem_iInter.mpr fun n => ?_
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨by linarith, hpos⟩
  rcases Metric.isOpen_iff.mp hopen 0 hmem with ⟨δ, hδ_pos, hball⟩
  rcases exists_nat_one_div_lt hδ_pos with ⟨n, hn⟩
  have hx : 1 / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact hn
  have hmem_n := (Set.mem_iInter.mp (hball hx)) n
  exact lt_irrefl _ hmem_n.2

/-- Smoke test: `isOpen_iUnion_euclidean` requires the openness hypothesis. -/
example : True := by
  fail_if_success
    have : IsOpen ({0} : Set (EuclideanSpace ℝ (Fin 1))) :=
      isOpen_iUnion_euclidean (G := fun _ : Unit => ({0} : Set (EuclideanSpace ℝ (Fin 1))))
  trivial

end QuantBible.RealAnalysis1.Module7.Chapter1.Checks
