import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NonSurjectivityToHigherDim

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NonSurjectivityToHigherDim
# Markdown Proof: [[Proof of Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the strict dimension inequality `dim V < dim W` and exhibits the identity map
-- `id : ℝ →ₗ[ℝ] ℝ`, which is linear and surjective.
/--
Demonstrates that removing the strict inequality `Module.finrank 𝔽 V < Module.finrank 𝔽 W`
admits a concrete linear map between finite-dimensional spaces, namely `id : ℝ →ₗ[ℝ] ℝ`,
that is surjective.
-/
lemma non_surjectivity_to_higher_dim_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] ℝ),
      Module.finrank ℝ ℝ = Module.finrank ℝ ℝ ∧
      Function.Surjective T := by
  exact ⟨LinearMap.id, rfl, Function.surjective_id⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `Function.Surjective T`.
example
    {𝔽 V W : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [AddCommGroup W]
    [Module 𝔽 W]
    [FiniteDimensional 𝔽 V]
    [FiniteDimensional 𝔽 W]
    (h_dim : Module.finrank 𝔽 V < Module.finrank 𝔽 W)
    (T : V →ₗ[𝔽] W) : True := by
  have _ := h_dim
  have _ := T
  fail_if_success
    (have _ : Function.Surjective T := by aesop)
  fail_if_success
    (have _ : Function.Surjective T := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.non_surjectivity_to_higher_dim_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_surjectivity_to_higher_dim_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
