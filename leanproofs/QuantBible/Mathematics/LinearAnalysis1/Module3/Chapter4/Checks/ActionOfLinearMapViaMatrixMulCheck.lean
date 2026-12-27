import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.ActionOfLinearMapViaMatrixMul
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 4
# Target: Audit and Counterexample Checks for `ActionOfLinearMapViaMatrixMul`
# Companion File: `ActionOfLinearMapViaMatrixMul`
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

/--
Hypothesis-sensitivity counterexample: if the linearity requirement on `T` is dropped,
a non-linear map `f : ℝ² → ℝ²` with `f(x₁, x₂) = (x₁ + 1, x₂)` can disagree with the matrix
constructed from its basis-image coordinates.
-/
lemma non_linear_map_counterexample :
    let b := Pi.basisFun ℝ (Fin 2)
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x => ![x 0 + 1, x 1]
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k => b.repr (f (b k)) j
    let v : Fin 2 → ℝ := ![0, 0]
    (Matrix.of fun j (_ : Fin 1) => b.repr (f v) j) ≠
      M * (Matrix.of fun k (_ : Fin 1) => b.repr v k) := by
  intro b f M v h_eq
  have h00 := congr_fun (congr_fun h_eq 0) 0
  simp [b, f, M, v, Matrix.mul_apply, Fin.sum_univ_two] at h00

/--
Poison-pill smoke test: standard automated tactics cannot derive the negation of the
main theorem from its premises.
-/
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    {n m : ℕ}
    (bV : Module.Basis (Fin n) F V)
    (bW : Module.Basis (Fin m) F W)
    (T : V →ₗ[F] W)
    (v : V) :
    (Matrix.of fun j (_ : Fin 1) => bW.repr (T v) j) =
      LinearMap.toMatrix bV bW T * (Matrix.of fun k (_ : Fin 1) => bV.repr v k) := by
  fail_if_success
    exfalso
    have _ := action_of_linear_map_via_matrix_mul bV bW T v
    exact False.elim (by assumption)
  exact action_of_linear_map_via_matrix_mul bV bW T v

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.non_linear_map_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_linear_map_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
