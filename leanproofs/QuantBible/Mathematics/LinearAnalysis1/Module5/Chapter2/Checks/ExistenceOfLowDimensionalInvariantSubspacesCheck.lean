import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceOfLowDimensionalInvariantSubspaces

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceOfLowDimensionalInvariantSubspaces
# Markdown Proof: [[Proof of Existence of Low-Dimensional Invariant Subspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the dimension premise (`1 ≤ finrank ℝ V`) and exhibits the zero-dimensional
-- real vector space `PUnit`, which has no invariant subspace of dimension 1 or 2.
/--
Demonstrates that removing the hypothesis `1 ≤ Module.finrank ℝ V` admits a
finite-dimensional real vector space with a linear operator that has no
invariant subspace of dimension 1 or 2.
-/
lemma exists_low_dim_invariant_subspaces_sensitivity_counterexample :
    ∃ (T : PUnit →ₗ[ℝ] PUnit),
      Module.finrank ℝ PUnit = 0 ∧
      ¬ (∃ W : Submodule ℝ PUnit, (∀ w ∈ W, T w ∈ W) ∧
        (Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2)) := by
  refine ⟨0, Module.finrank_zero_of_subsingleton, ?_⟩
  rintro ⟨W, _, hdim⟩
  have h0 : Module.finrank ℝ W = 0 := Module.finrank_zero_of_subsingleton
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*}
    [AddCommGroup V]
    [Module ℝ V]
    [FiniteDimensional ℝ V]
    (h_dim : 2 ≤ Module.finrank ℝ V)
    (T : V →ₗ[ℝ] V) : True := by
  have _ := h_dim
  have _ := T
  fail_if_success
    (have _ : ¬ (∃ W : Submodule ℝ V, (∀ w ∈ W, T w ∈ W) ∧ Module.finrank ℝ W = 2) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ W : Submodule ℝ V, (∀ w ∈ W, T w ∈ W) ∧ Module.finrank ℝ W = 2) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks.exists_low_dim_invariant_subspaces_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_low_dim_invariant_subspaces_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks
