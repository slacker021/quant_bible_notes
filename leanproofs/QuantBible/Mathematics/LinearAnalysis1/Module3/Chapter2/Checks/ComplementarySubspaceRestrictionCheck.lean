import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.ComplementarySubspaceRestriction

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.ComplementarySubspaceRestriction
# Markdown Proof: [[Proof of Complementary-Subspace Restriction onto the Range]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the trivial-intersection condition and verifies that even on a 2D space,
-- choosing `U = ker T` fails to capture the range of the first-coordinate projection.
/--
Demonstrates that without selecting a complementary subspace `U` (for instance,
taking `U = ker T`), the image `T '' U` collapses to `{0}` and fails to equal
`LinearMap.range T` for the first-coordinate projection `T(x₁, x₂) = x₁`.
-/
lemma complementary_subspace_restriction_onto_range_sensitivity_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (U : Submodule ℝ (Fin 2 → ℝ)),
      (T '' (U : Set (Fin 2 → ℝ))) ≠ (LinearMap.range T : Set ℝ) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => v 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨T, LinearMap.ker T, ?_⟩
  intro h_eq
  have h_mem : (1 : ℝ) ∈ (LinearMap.range T : Set ℝ) := ⟨fun _ => 1, rfl⟩
  rw [← h_eq] at h_mem
  rcases h_mem with ⟨u, hu, hu_eq⟩
  have h_zero : T u = 0 := hu
  rw [h_zero] at hu_eq
  norm_num at hu_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 V W : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [FiniteDimensional 𝔽 V]
    [AddCommGroup W]
    [Module 𝔽 W]
    (T : V →ₗ[𝔽] W) : True := by
  have _ := T
  fail_if_success
    (have _ :
        ¬ ∃ U : Submodule 𝔽 V,
          U ⊓ LinearMap.ker T = ⊥ ∧
          (T '' (U : Set V)) = (LinearMap.range T : Set W) := by aesop)
  fail_if_success
    (have _ :
        ¬ ∃ U : Submodule 𝔽 V,
          U ⊓ LinearMap.ker T = ⊥ ∧
          (T '' (U : Set V)) = (LinearMap.range T : Set W) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.complementary_subspace_restriction_onto_range_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complementary_subspace_restriction_onto_range_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
