/-
# Volume: Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Audit Target: `change_of_basis_congruence_formula`
# Primary Module:
#   QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.ChangeOfBasisCongruenceFormula
-/

import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.ChangeOfBasisCongruenceFormula

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks

open Matrix

/--
Demonstrates that omitting the transpose on `C` (replacing `Cᵀ * B * C` with `C * B * C`)
fails on the explicit witness matrices `B = ![![1, 0], ![0, 2]]` and `C = ![![1, 0], ![1, 1]]`.
-/
theorem congruence_formula_transpose_counterexample :
    ∃ (B C : Matrix (Fin 2) (Fin 2) ℝ),
      B = ![![1, 0], ![0, 2]] ∧
      C = ![![1, 0], ![1, 1]] ∧
      Cᵀ * B * C ≠ C * B * C := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 2]]
  let C : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![1, 1]]
  refine ⟨B, C, rfl, rfl, ?_⟩
  intro h
  have h00 : (Cᵀ * B * C) 0 0 = (C * B * C) 0 0 := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] at h00
  norm_num [B, C] at h00

/--
Smoke test verifying that automated solvers cannot derive the negation of
`change_of_basis_congruence_formula` from its premises.
-/
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {n : ℕ}
    (e f : Module.Basis (Fin n) 𝔽 V)
    (β : LinearMap.BilinForm 𝔽 V)
    (A B C : Matrix (Fin n) (Fin n) 𝔽)
    (_hA : A = LinearMap.BilinForm.toMatrix e β)
    (_hB : B = LinearMap.BilinForm.toMatrix f β)
    (_hC : C = LinearMap.toMatrix e f (LinearMap.id : V →ₗ[𝔽] V)) :
    True := by
  fail_if_success (have _ : A ≠ Cᵀ * B * C := by tauto)
  trivial

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks.congruence_formula_transpose_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms congruence_formula_transpose_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks
