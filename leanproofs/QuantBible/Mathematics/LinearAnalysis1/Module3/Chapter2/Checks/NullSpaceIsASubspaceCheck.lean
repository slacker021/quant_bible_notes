import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NullSpaceIsASubspace

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NullSpaceIsASubspace
# Markdown Proof: [[Proof that the Null Space Is a Subspace]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops linearity of `T` and exhibits a nonlinear map `T : ℝ → ℝ` whose zero set
-- `{x ∈ ℝ | T x = 0}` is not a subspace of `ℝ`.
/--
Demonstrates that removing the linearity premise admits a concrete function
`T : ℝ → ℝ`, namely `T(x) = x - 1`, whose zero set `{1}` fails to be a subspace
of `ℝ` because it does not contain `0`.
-/
lemma null_space_is_a_subspace_sensitivity_counterexample :
    ∃ T : ℝ → ℝ, ¬ ∃ U : Submodule ℝ ℝ, (U : Set ℝ) = {x : ℝ | T x = 0} := by
  refine ⟨fun x => x - 1, ?_⟩
  rintro ⟨U, hU⟩
  have h_zero_mem : (0 : ℝ) ∈ (U : Set ℝ) := U.zero_mem
  rw [hU] at h_zero_mem
  norm_num at h_zero_mem

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 V W : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [AddCommGroup W]
    [Module 𝔽 W]
    (T : V →ₗ[𝔽] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ ∃ U : Submodule 𝔽 V, (U : Set V) = {v : V | T v = 0} := by aesop)
  fail_if_success
    (have _ : ¬ ∃ U : Submodule 𝔽 V, (U : Set V) = {v : V | T v = 0} := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.null_space_is_a_subspace_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms null_space_is_a_subspace_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
