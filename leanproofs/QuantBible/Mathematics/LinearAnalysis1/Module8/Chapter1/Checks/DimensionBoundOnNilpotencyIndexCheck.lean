import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.DimensionBoundOnNilpotencyIndex

/-!
# Audit File for: DimensionBoundOnNilpotencyIndex
# Markdown Proof: [[Proof of Dimension Bound on Nilpotency Index]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the nilpotence hypothesis admits a concrete operator
on `Fin 2 → ℝ` (the identity operator) for which `N ^ finrank ≠ 0`.
-/
lemma dimension_bound_sensitivity_counterexample :
    ∃ (N : Module.End ℝ (Fin 2 → ℝ)),
      0 < Module.finrank ℝ (Fin 2 → ℝ) ∧
      ¬ IsNilpotent N ∧
      N ^ Module.finrank ℝ (Fin 2 → ℝ) ≠ 0 := by
  refine ⟨1, ?_, ?_, ?_⟩
  · norm_num [Module.finrank_fin_fun]
  · intro ⟨k, hk⟩
    rw [one_pow] at hk
    have h := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![1, 0] 0) hk
    norm_num at h
  · intro h_zero
    rw [one_pow] at h_zero
    have h := congrArg (fun f : Module.End ℝ (Fin 2 → ℝ) => f ![1, 0] 0) h_zero
    norm_num at h

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*}
    [Field F]
    [AddCommGroup V]
    [Module F V]
    [FiniteDimensional F V]
    (N : Module.End F V)
    (h_dim_pos : 0 < Module.finrank F V)
    (h_nilp : IsNilpotent N) : True := by
  have _ := N
  have _ := h_dim_pos
  have _ := h_nilp
  fail_if_success
    (have _ : N ^ Module.finrank F V ≠ 0 := by aesop)
  fail_if_success
    (have _ : N ^ Module.finrank F V ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.dimension_bound_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_bound_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
