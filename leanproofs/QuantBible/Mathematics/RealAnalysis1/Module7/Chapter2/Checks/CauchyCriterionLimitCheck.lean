import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.CauchyCriterionLimit

/-!
# Checks for Cauchy Criterion for the Existence of a Limit in `ℝ^n`

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that
vanishing oscillation cannot be dropped from `cauchy_criterion_limit_euclidean`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Hypothesis-sensitivity counterexample: the oscillating sequence `k ↦ (-1)^k` in `ℝ^1`
has no limit along `natAtTopBasis.filter`, showing vanishing oscillation cannot be dropped
from `cauchy_criterion_limit_euclidean`. -/
theorem oscillating_seq_no_limit :
    ¬ ∃ A : EuclideanSpace ℝ (Fin 1),
      Tendsto (fun k : ℕ => EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ k))
        natAtTopBasis.filter (nhds A) := by
  rintro ⟨A, hlim⟩
  have h := (cauchy_criterion_limit_euclidean natAtTopBasis
    (fun s hs => by
      obtain ⟨n, rfl⟩ := hs
      exact ⟨n, Set.mem_Ici.mpr le_rfl⟩)
    (fun k : ℕ => EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ k))).mp ⟨A, hlim⟩
  obtain ⟨s, hsB, hbdd, hdiam⟩ := h 1 zero_lt_one
  obtain ⟨n, rfl⟩ := hsB
  have hmem_even : 2 * n ∈ Set.Ici n := Set.mem_Ici.mpr (by omega)
  have hmem_odd : 2 * n + 1 ∈ Set.Ici n := Set.mem_Ici.mpr (by omega)
  have hdist_le :
      dist (EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ (2 * n)))
           (EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ (2 * n + 1))) ≤
      Metric.diam ((fun k : ℕ => EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ k)) '' Set.Ici n) :=
    Metric.dist_le_diam_of_mem hbdd ⟨2 * n, hmem_even, rfl⟩ ⟨2 * n + 1, hmem_odd, rfl⟩
  have hdist_eq :
      dist (EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ (2 * n)))
           (EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ (2 * n + 1))) = 2 := by
    rw [EuclideanSpace.dist_eq]
    simp [pow_mul, pow_succ, Real.dist_eq]
    norm_num
  linarith

/-- Smoke test: the oscillation bound `Metric.diam < 1` fails for `k ↦ (-1)^k` on `Ici 0`. -/
example : True := by
  fail_if_success
    have _ : dist (EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ 0))
                  (EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ 1)) < 1 := by
      rw [EuclideanSpace.dist_eq]
      simp
      norm_num
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
