import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.InvertibilityOfUnipotentPerturbations

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module8.Chapter1.InvertibilityOfUnipotentPerturbations
# Markdown Proof: [[Proof of Invertibility of Unipotent Perturbations of Nilpotent Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the nilpotency hypothesis `N ^ m = 0` from Proposition 1 allows
`1 - N` to fail to be invertible: taking `N = 1` on `ℝ` gives `1 - N = 0`, which is not a unit.
-/
lemma unipotent_perturbation_sensitivity_counterexample :
    ∃ (N : Module.End ℝ ℝ) (m : ℕ),
      1 ≤ m ∧ ¬ IsUnit (1 - N) := by
  refine ⟨1, 1, le_rfl, ?_⟩
  rw [sub_self]
  exact not_isUnit_zero

/--
Demonstrates that dropping the nonzero scalar hypothesis `lam ≠ 0` from Proposition 2 allows
`lam • 1 + N` to fail to be invertible even when `N` is nilpotent: taking `N = 0`, `m = 1`,
and `lam = 0` on `ℝ` yields the zero operator.
-/
lemma shifted_nilpotent_sensitivity_counterexample :
    ∃ (N : Module.End ℝ ℝ) (m : ℕ) (lam : ℝ),
      1 ≤ m ∧ N ^ m = 0 ∧ ¬ IsUnit (lam • (1 : Module.End ℝ ℝ) + N) := by
  refine ⟨0, 1, 0, le_rfl, by simp, ?_⟩
  simp

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    (N : Module.End 𝕜 V)
    (m : ℕ)
    (lam : 𝕜)
    (h_m : 1 ≤ m)
    (h_nil : N ^ m = 0)
    (h_lam : lam ≠ 0) : True := by
  have _ : 1 ≤ m ∧ N ^ m = 0 ∧ lam ≠ 0 := ⟨h_m, h_nil, h_lam⟩
  fail_if_success
    (have _ : ¬ IsUnit (1 - N) := by aesop)
  fail_if_success
    (have _ : ¬ IsUnit (lam • (1 : Module.End 𝕜 V) + N) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.Checks.unipotent_perturbation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unipotent_perturbation_sensitivity_counterexample

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter1.Checks.shifted_nilpotent_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shifted_nilpotent_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module8.Chapter1.Checks
