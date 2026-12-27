import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.AlgebraicPropertiesOfMatrixMultiplication

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Chapter 3: Matrices
# Target: Audit Checks for Algebraic Properties of Matrix Multiplication
# Markdown Proof: [[Proof of Algebraic Properties of Matrix Multiplication]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3
open scoped Matrix

/--
Demonstrates that matrix multiplication is not commutative in general,
confirming that the algebraic properties proved in Chapter 3 do not imply
commutativity.
-/
lemma matrix_mul_not_commutative_counterexample :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ), A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then 0 else 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then 0 else 1
  refine ⟨A, B, ?_⟩
  intro h
  have h00 : (A * B) 0 0 = (B * A) 0 0 := congrFun (congrFun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  simp [A, B, Fin.univ_succ] at h00

/--
Smoke test confirming that automated tactics cannot derive the negation of
left distributivity from its premises.
-/
example
    {𝔽 : Type*} [Field 𝔽] {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝔽)
    (B C : Matrix (Fin n) (Fin p) 𝔽) :
    A * (B + C) = A * B + A * C := by
  fail_if_success
    have : A * (B + C) ≠ A * B + A * C := by assumption
  exact matrix_mul_add A B C

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks.matrix_mul_not_commutative_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_mul_not_commutative_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.Checks
