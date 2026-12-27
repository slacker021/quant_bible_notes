import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.ScalarMultipleClassificationOnOneDimSpaces
import Mathlib.Tactic.Linarith

/-!
# Audit File for: ScalarMultipleClassificationOnOneDimSpaces
# Markdown Proof: [[Proof of Scalar-Multiple Classification of Operators on One-Dimensional Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the dimension-one hypothesis allows a linear operator
on `ℝ × ℝ` (dimension 2) that is not a scalar multiple of the identity operator.
-/
lemma scalar_multiple_classification_sensitivity_counterexample :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      Module.finrank ℝ (ℝ × ℝ) ≠ 1 ∧
      ¬ (∃ lam : ℝ, T = lam • LinearMap.id) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := LinearMap.prod (LinearMap.fst ℝ ℝ ℝ) 0
  refine ⟨T, ?_, ?_⟩
  · have h_dim : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      rw [Module.finrank_prod, Module.finrank_self]
    omega
  · rintro ⟨lam, h_eq⟩
    have h_e1 : T (1, 0) = (lam • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) (1, 0) :=
      congrArg (fun f => f (1, 0)) h_eq
    have h_e2 : T (0, 1) = (lam • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))) (0, 1) :=
      congrArg (fun f => f (0, 1)) h_eq
    have h_lam1 : lam = 1 := by
      have := congrArg Prod.fst h_e1
      simpa [T] using this.symm
    have h_lam0 : lam = 0 := by
      have := congrArg Prod.snd h_e2
      simpa [T] using this.symm
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    (h_dim : Module.finrank K V = 1)
    (T : V →ₗ[K] V) : True := by
  have _ := h_dim
  have _ := T
  fail_if_success
    (have _ : ¬ (∃! lam : K, T = lam • LinearMap.id) := by aesop)
  fail_if_success
    (have _ : ¬ (∃! lam : K, T = lam • LinearMap.id) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks.scalar_multiple_classification_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalar_multiple_classification_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks
