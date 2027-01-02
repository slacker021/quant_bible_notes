import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.MetricAxiomsAndCoordEquiv

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.MetricAxiomsAndCoordEquiv
# Markdown Proof: [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean
  Distance]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the hypothesis `1 ≤ m` permits the degenerate case
`m = 0`, where `Fin 0` is empty and no coordinate index exists for the
coordinate-wise equivalence statement.
-/
lemma euclidean_coord_equiv_dimension_sensitivity :
    ∃ (m : ℕ), ¬ (1 ≤ m) ∧ IsEmpty (Fin m) := by
  refine ⟨0, by norm_num, ?_⟩
  infer_instance

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (m : ℕ)
    (hm : 1 ≤ m)
    (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin m)) : True := by
  have _ := hm
  have _ := (x₁, x₂, x₃)
  fail_if_success
    (have _ : ¬ (0 ≤ dist x₁ x₂) := by aesop)
  fail_if_success
    (have _ : ¬ (dist x₁ x₃ ≤ dist x₁ x₂ + dist x₂ x₃) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks.euclidean_coord_equiv_dimension_sensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclidean_coord_equiv_dimension_sensitivity

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks
