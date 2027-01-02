import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.SequentialCharLimits

/-!
# Checks for Sequential Characterization of Limits in `ℝ^m`

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that
the punctured-domain condition `x k ∈ E \ {a}` (excluding `x k = a`) cannot be dropped
from `sequential_char_limits`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Hypothesis-sensitivity counterexample: the removable-discontinuity function
`f(x) = e_0` if `x = 0` and `0` otherwise has limit `0` as `x → 0` along `ℝ^1 \ {0}`,
yet the constant sequence `x_k = 0` (which violates `x_k ≠ 0`) converges to `0` while
`f(x_k) = e_0` does not converge to `0`. -/
theorem removable_discontinuity_puncture_required :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x => if x = 0 then EuclideanSpace.single 0 1 else 0
    Tendsto f (nhdsWithin 0 (Set.univ \ {0})) (nhds 0) ∧
      ∃ x : ℕ → EuclideanSpace ℝ (Fin 1),
        (∀ k, x k ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) ∧
        Tendsto x atTop (nhds 0) ∧
        ¬ Tendsto (fun k => f (x k)) atTop (nhds 0) := by
  intro f
  refine ⟨?_, fun _ => 0, fun _ => trivial, tendsto_const_nhds, ?_⟩
  · have hcongr : f =ᶠ[nhdsWithin 0 (Set.univ \ {0})] fun _ => 0 := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      have hne : x ≠ 0 := hx.2
      simp [f, hne]
    exact tendsto_const_nhds.congr' hcongr.symm
  · intro hlim
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim 1 zero_lt_one
    have h := hN N le_rfl
    simp [f, dist_zero_right, PiLp.norm_single] at h

/-- Smoke test: `e_0` is not within distance `1` of `0` in `ℝ^1`. -/
example : True := by
  fail_if_success
    have _ : dist (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 < 1 := by
      simp [dist_zero_right, PiLp.norm_single]
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
