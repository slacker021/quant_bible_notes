import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.MatrixOfBilinearFormComposedWithOperator

/-!
# Audit File for: MatrixOfBilinearFormComposedWithOperator
# Markdown Proof: [[Proof of Matrix of a Bilinear Form Composed with an Operator]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks

open Matrix

-- Audit 1: Kernel-Checked Sensitivity Check
-- Demonstrates that the transpose in `M(ρ) = M(T)ᵀ M(β)` cannot be omitted.
/--
Demonstrates that omitting the transpose on `M(T)` in the identity for `ρ(u, v) = β(T u, v)`
fails on a concrete `2 × 2` model over `ℝ`.
-/
lemma transpose_necessary_counterexample :
    ∃ (e : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ))
      (β : LinearMap.BilinForm ℝ (Fin 2 → ℝ))
      (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      LinearMap.BilinForm.toMatrix e (LinearMap.comp β T) ≠
        LinearMap.toMatrix e e T * LinearMap.BilinForm.toMatrix e β := by
  let e : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let β : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
    (LinearMap.BilinForm.toMatrix e).symm !![1, 0; 0, 2]
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    (LinearMap.toMatrix e e).symm !![0, 1; 0, 0]
  refine ⟨e, β, T, ?_⟩
  have hβ : LinearMap.BilinForm.toMatrix e β = !![1, 0; 0, 2] :=
    (LinearMap.BilinForm.toMatrix e).apply_symm_apply _
  have hT : LinearMap.toMatrix e e T = !![0, 1; 0, 0] :=
    (LinearMap.toMatrix e e).apply_symm_apply _
  have h_main :=
    (matrix_of_bilinear_form_composed_with_operator (by decide : 1 ≤ 2) e β T).2
  rw [h_main, hβ, hT]
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n : ℕ}
    (h_dim : 1 ≤ n)
    (e : Module.Basis (Fin n) F V)
    (β : LinearMap.BilinForm F V)
    (T : V →ₗ[F] V) : True := by
  have _ := h_dim
  have _ := (e, β, T)
  fail_if_success
    (have _ :
        LinearMap.BilinForm.toMatrix e (β.compl₂ T) ≠
          LinearMap.BilinForm.toMatrix e β * LinearMap.toMatrix e e T := by aesop)
  fail_if_success
    (have _ :
        LinearMap.BilinForm.toMatrix e (LinearMap.comp β T) ≠
          (LinearMap.toMatrix e e T)ᵀ * LinearMap.BilinForm.toMatrix e β := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks.transpose_necessary_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transpose_necessary_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.Checks
