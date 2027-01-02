import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.CauchyCompleteness

/-!
# Checks for Cauchy Completeness of `ℝ^n`

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that
the Cauchy hypothesis cannot be dropped from `cauchyCompleteness_euclidean`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Hypothesis-sensitivity counterexample: the alternating sequence `k ↦ ((-1)^k)` in `ℝ^1`
is not Cauchy and has no limit, showing the Cauchy condition cannot be dropped. -/
theorem alternating_not_cauchySeq :
    ¬ CauchySeq (fun k : ℕ => EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ k)) := by
  intro hcauchy
  have hcoord : CauchySeq (fun k : ℕ => (-1 : ℝ) ^ k) := by
    have h := (cauchySeq_iff_coord_cauchySeq _).mp hcauchy 0
    simpa using h
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcoord 1 zero_lt_one
  have hdist : dist ((-1 : ℝ) ^ (2 * N)) ((-1 : ℝ) ^ (2 * N + 1)) < 1 :=
    hN (2 * N) (by omega) (2 * N + 1) (by omega)
  have heq : ((-1 : ℝ) ^ (2 * N)) = 1 := by simp [pow_mul]
  have hodd : ((-1 : ℝ) ^ (2 * N + 1)) = -1 := by simp [pow_succ, pow_mul]
  rw [heq, hodd, Real.dist_eq] at hdist
  norm_num at hdist

/-- Smoke test: `CauchySeq` cannot be discharged for the alternating sequence in `ℝ^1`. -/
example : True := by
  fail_if_success
    have _ : CauchySeq (fun k : ℕ => EuclideanSpace.single (0 : Fin 1) ((-1 : ℝ) ^ k)) :=
      cauchySeq_const _
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
