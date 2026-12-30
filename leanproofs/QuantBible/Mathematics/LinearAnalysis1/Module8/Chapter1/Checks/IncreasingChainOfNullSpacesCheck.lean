import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.IncreasingChainOfNullSpaces

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.IncreasingChainOfNullSpaces
# Markdown Proof: [[Proof of Increasing Chain of Null Spaces of Operator Powers]]
# Purpose: Kernel-checked non-strictness counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Counterexample Showing the Chain Need Not Be Strictly Increasing
/--
Demonstrates that for the identity operator on `ℝ²`, the increasing chain of
null spaces is constant at `⊥`, so strict inclusion does not hold in general.
-/
lemma increasing_chain_of_null_spaces_not_strict_counterexample :
    ∃ (T : Module.End ℝ (Fin 2 → ℝ)),
      ¬ (LinearMap.ker (T ^ 0) < LinearMap.ker (T ^ 1)) := by
  refine ⟨1, ?_⟩
  simp

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : Module.End F V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (LinearMap.ker (T ^ 0) = ⊥ ∧
        (∀ k : ℕ, LinearMap.ker (T ^ k) ≤ LinearMap.ker (T ^ (k + 1))) ∧
        (∀ k : ℕ, ∀ v ∈ LinearMap.ker (T ^ k), T v ∈ LinearMap.ker (T ^ k))) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.ker (T ^ 0) = ⊥ ∧
        (∀ k : ℕ, LinearMap.ker (T ^ k) ≤ LinearMap.ker (T ^ (k + 1))) ∧
        (∀ k : ℕ, ∀ v ∈ LinearMap.ker (T ^ k), T v ∈ LinearMap.ker (T ^ k))) := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.increasing_chain_of_null_spaces_not_strict_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms increasing_chain_of_null_spaces_not_strict_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
