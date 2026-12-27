import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.RealizabilityNullSpacesRanges

/-!
# Audit File for:
  QuantBible.LinearAnalysis1.Module3.Chapter2.RealizabilityNullSpacesRanges
# Markdown Proof: [[Proof of Realizability of Prescribed Null Spaces and Ranges]]
# Purpose: Kernel-checked sanity test and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Non-Realizability Counterexample
-- When `finrank X + finrank Y ≠ finrank V`, no linear map can realize both `X` and `Y`.
/--
Demonstrates that no linear map `(Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` has both
`ker T = ⊥` and `range T = ⊥`, confirming the dimension condition in Proposition 2.
-/
lemma non_realizability_counterexample :
    ¬ ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      LinearMap.ker T = ⊥ ∧ LinearMap.range T = ⊥ := by
  intro h
  have h_dim :=
    (realizability_of_prescribed_null_space_and_range
      (⊥ : Submodule ℝ (Fin 2 → ℝ)) (⊥ : Submodule ℝ (Fin 2 → ℝ))).mp h
  rw [finrank_bot, Module.finrank_fin_fun ℝ] at h_dim
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (U : Submodule F V) : True := by
  have _ := U
  fail_if_success
    (have _ : ¬ ((∃ T : V →ₗ[F] W, LinearMap.ker T = U) ↔
        Module.finrank F V - Module.finrank F W ≤ Module.finrank F U) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.non_realizability_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_realizability_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
