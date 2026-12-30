/-
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.SelfAdjointUnitaryOperatorsAsOrthogonalReflections
# Markdown Proof: [[Proof of Self-Adjoint Unitary Operators as Orthogonal Reflections]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.SelfAdjointUnitaryOperatorsAsOrthogonalReflections

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the self-adjointness hypothesis from condition (a) and exhibits a unitary
-- operator on `ℝ²` (a quarter-turn rotation) whose square is `-id`, so it cannot
-- be written as `2 • P - id` for any idempotent operator `P`.
/--
Demonstrates that removing self-adjointness admits a unitary operator on `ℝ²`
(rotation by `π / 2`) that is not an orthogonal reflection.
-/
lemma self_adjoint_unitary_sensitivity_counterexample :
    ∃ (R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      LinearMap.adjoint R * R = LinearMap.id ∧
      ¬ (LinearMap.adjoint R = R) ∧
      ¬ (∃ P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
          LinearMap.adjoint P = P ∧
          P * P = P ∧
          R = (2 : ℝ) • P - LinearMap.id) := by
  let R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -v 1 else v 0)
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }
  let e₀ : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
  have h_unit : LinearMap.adjoint R * R = LinearMap.id := by
    apply LinearMap.ext
    intro u
    refine ext_inner_right ℝ fun v => ?_
    rw [mul_apply_eq_comp, LinearMap.adjoint_inner_left]
    simp [R, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have h_not_sa : ¬ (LinearMap.adjoint R = R) := by
    intro h_sa
    have h_inner : ⟪LinearMap.adjoint R e₀, R e₀⟫_ℝ = ⟪R e₀, R e₀⟫_ℝ := by
      rw [h_sa]
    have h_lhs : ⟪LinearMap.adjoint R e₀, R e₀⟫_ℝ = -1 := by
      rw [LinearMap.adjoint_inner_left]
      simp [R, e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have h_rhs : ⟪R e₀, R e₀⟫_ℝ = 1 := by
      simp [R, e₀, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    linarith
  have h_not_refl : ¬ (∃ P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2),
      LinearMap.adjoint P = P ∧ P * P = P ∧ R = (2 : ℝ) • P - LinearMap.id) := by
    intro h_refl
    have h_tfae := self_adjoint_unitary_tfae R
    have h_sa_unit := (h_tfae.out 1 0).mp h_refl
    exact h_not_sa h_sa_unit.1
  exact ⟨R, h_unit, h_not_sa, h_not_refl⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (S : V →ₗ[𝕜] V)
    (h_sa : LinearMap.adjoint S = S)
    (h_unit : LinearMap.adjoint S * S = LinearMap.id) : True := by
  have _ := (S, h_sa, h_unit)
  fail_if_success
    (have _ : ¬ (∃ U : Submodule 𝕜 V, (∀ u ∈ U, S u = u) ∧ (∀ w ∈ Uᗮ, S w = -w)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ U : Submodule 𝕜 V, (∀ u ∈ U, S u = u) ∧ (∀ w ∈ Uᗮ, S w = -w)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.self_adjoint_unitary_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_unitary_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
