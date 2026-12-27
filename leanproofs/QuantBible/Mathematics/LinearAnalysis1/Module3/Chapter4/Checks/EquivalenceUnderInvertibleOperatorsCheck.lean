import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EquivalenceUnderInvertibleOperators

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.EquivalenceUnderInvertibleOperators
# Markdown Proof: [[Proof of Equivalence of Linear Maps under Invertible Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the null-space equality premise of Proposition 1 and exhibits two linear maps
-- on `Fin 2 → ℝ` for which no invertible operator `E` satisfies `S = E ∘ T`.
/--
Demonstrates that removing the premise `LinearMap.ker S = LinearMap.ker T`
from Proposition 1 admits concrete linear maps `S, T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)`
for which no invertible operator `E` satisfies `S = E ∘ T`.
-/
lemma equivalence_left_invertible_sensitivity_counterexample :
    ∃ (S T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      LinearMap.ker S ≠ LinearMap.ker T ∧
      ¬ ∃ E : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ), S = E.toLinearMap.comp T := by
  refine ⟨LinearMap.id, 0, ?_, ?_⟩
  · intro h
    have h_mem : (fun _ : Fin 2 => (1 : ℝ)) ∈ LinearMap.ker (0 : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) :=
      by simp
    rw [← h] at h_mem
    have h0 := congrFun h_mem 0
    norm_num at h0
  · rintro ⟨E, h_eq⟩
    have h_zero := congrFun (congrFun (congrArg DFunLike.coe h_eq) (fun _ => 1)) 0
    simp at h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F V W : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [AddCommGroup W]
    [Module F W]
    [FiniteDimensional F W]
    (S T : V →ₗ[F] W)
    (h_ker : LinearMap.ker S = LinearMap.ker T) : True := by
  have _ := h_ker
  fail_if_success
    (have _ : ¬ (∃ E : W ≃ₗ[F] W, S = E.toLinearMap.comp T) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ E : W ≃ₗ[F] W, S = E.toLinearMap.comp T) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.equivalence_left_invertible_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_left_invertible_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
