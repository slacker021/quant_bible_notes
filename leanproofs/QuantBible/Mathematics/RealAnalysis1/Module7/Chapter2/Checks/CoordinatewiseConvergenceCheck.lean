import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.CoordinatewiseConvergence

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.CoordinatewiseConvergence
# Markdown Proof: [[Proof of the Coordinatewise Characterization of Convergence in R^n]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the hypothesis `1 ≤ n` permits the degenerate dimension `n = 0`,
where `Fin 0` is empty and the coordinatewise side holds vacuously while `ε / √n` is `0`.
-/
lemma coordinatewise_convergence_dimension_sensitivity :
    ∃ (n : ℕ), ¬ (1 ≤ n) ∧ IsEmpty (Fin n) := by
  refine ⟨0, by norm_num, ?_⟩
  infer_instance

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {X : Type*} [Nonempty X]
    (B : FilterBasis X)
    (n : ℕ) (hn : 1 ≤ n)
    (f : X → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n)) : True := by
  have _ := hn
  have _ := (B, f, A)
  fail_if_success
    (have _ : ∀ ε > 0, ∃ U ∈ B, ∀ x ∈ U, dist (f x) A < ε := by aesop)
  fail_if_success
    (have _ : ∀ i : Fin n, ∀ ε > 0, ∃ U ∈ B, ∀ x ∈ U, |f x i - A i| < ε := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks.coordinatewise_convergence_dimension_sensitivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinatewise_convergence_dimension_sensitivity

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
