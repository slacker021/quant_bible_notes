import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NonInjectivityToLowerDim

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NonInjectivityToLowerDim
# Markdown Proof: [[Proof of Non-Injectivity of Linear Maps to Lower-Dimensional Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Weakening `finrank W < finrank V` to `finrank W = finrank V` admits the identity
-- map on `ℝ²`, which is injective.
/--
Demonstrates that the strict inequality `Module.finrank 𝔽 W < Module.finrank 𝔽 V`
is necessary: when `dim W = dim V = 2`, the identity map on `ℝ²` is injective.
-/
lemma non_injective_of_finrank_lt_sensitivity_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      Module.finrank ℝ (Fin 2 → ℝ) = Module.finrank ℝ (Fin 2 → ℝ) ∧
      Function.Injective T := by
  exact ⟨LinearMap.id, rfl, Function.injective_id⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W)
    (h_dim : Module.finrank 𝔽 W < Module.finrank 𝔽 V) : True := by
  have _ := T
  have _ := h_dim
  fail_if_success
    (have _ : Function.Injective T := by aesop)
  fail_if_success
    (have _ : Function.Injective T := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.non_injective_of_finrank_lt_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_injective_of_finrank_lt_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
