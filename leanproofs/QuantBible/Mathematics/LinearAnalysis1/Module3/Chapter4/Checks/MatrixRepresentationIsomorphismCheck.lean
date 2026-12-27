import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.MatrixRepresentationIsomorphism

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 4
# Target: Audit and Sensitivity Checks for Matrix-Representation Isomorphism
# Markdown Proof: [[Proof of Matrix-Representation Isomorphism]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4

/--
Sensitivity counterexample: the constant zero map `(Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) ↦ 0`
is not surjective onto `Matrix (Fin 2) (Fin 2) ℝ`.
-/
theorem zero_matrix_map_not_surjective :
    ¬ Function.Surjective
        (0 : ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℝ) := by
  intro h
  rcases h (1 : Matrix (Fin 2) (Fin 2) ℝ) with ⟨_, hT⟩
  have h00 := congrFun (congrFun hT 0) 0
  simp at h00

/--
Lightweight poison-pill smoke test verifying that standard automation cannot refute
the injectivity of `LinearMap.toMatrix`.
-/
example
    {F : Type*} [Field F]
    {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {n m : ℕ}
    (bV : Module.Basis (Fin n) F V)
    (bW : Module.Basis (Fin m) F W) :
    Function.Injective (LinearMap.toMatrix bV bW) := by
  fail_if_success
    exfalso
    contradiction
  exact matrix_rep_injective bV bW

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.zero_matrix_map_not_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_matrix_map_not_surjective

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
