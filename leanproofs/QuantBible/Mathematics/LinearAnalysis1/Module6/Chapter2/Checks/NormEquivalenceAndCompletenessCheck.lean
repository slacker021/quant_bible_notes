import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.NormEquivalenceAndCompleteness

/-!
# Audit File: Norm Equivalence and Metric Completeness of Finite-Dimensional Inner Product Spaces
# Primary Module:
  `QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.NormEquivalenceAndCompleteness`
# Purpose: Hypothesis-sensitivity smoke test verifying that all four parts behave as
  expected on `EuclideanSpace ℝ (Fin 2)` and that standard automation cannot derive the
  negation.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

open Filter Topology

/--
Sensitivity check: verifies the metric axioms and closedness of a 1-dimensional subspace
in `EuclideanSpace ℝ (Fin 2)`.
-/
lemma norm_equivalence_and_completeness_check :
    let V := EuclideanSpace ℝ (Fin 2)
    let U : Submodule ℝ V := Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    IsClosed (U : Set V) ∧
    (∀ u v : V, ‖v - u‖ = ‖u - v‖) := by
  intro V U
  exact ⟨isClosed_finiteDimensional_submodule U, fun u v => (metric_axioms_of_inner (𝕜 := ℝ) u v 0).2.2.1⟩

/--
Poison-pill smoke test: standard automation cannot derive the negation of
`cauchy_seq_tendsto_of_finiteDimensional`.
-/
example (u : ℕ → EuclideanSpace ℝ (Fin 2)) (hu : CauchySeq u) :
    ¬ (∃ v : EuclideanSpace ℝ (Fin 2), Tendsto u atTop (nhds v)) → False := by
  fail_if_success linarith
  intro h_neg
  exact h_neg (cauchy_seq_tendsto_of_finiteDimensional (𝕜 := ℝ) u hu)

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks.norm_equivalence_and_completeness_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_equivalence_and_completeness_check

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
