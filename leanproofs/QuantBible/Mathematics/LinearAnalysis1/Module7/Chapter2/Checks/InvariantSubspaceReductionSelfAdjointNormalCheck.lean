import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.InvariantSubspaceReductionSelfAdjointNormal

/-!
# Audit File for: InvariantSubspaceReductionSelfAdjointNormal
# Markdown Proof: [[Proof of Invariant Subspace Reduction for Self-Adjoint and Normal Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

open Submodule

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the normality/self-adjointness hypothesis and exhibits a concrete operator on ℝ²
-- with an invariant subspace U whose orthogonal complement Uᗮ is not invariant under T.
/--
Demonstrates that removing the normality premise admits a concrete operator
`T(x₀, x₁) = (x₁, 0)` on `EuclideanSpace ℝ (Fin 2)` and invariant subspace
`U = span {(1, 0)}` for which `Uᗮ` is not invariant under `T`.
-/
lemma invariant_subspace_reduction_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      (∀ u ∈ U, T u ∈ U) ∧
      ¬ (∀ w ∈ Uᗮ, T w ∈ Uᗮ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => x 1 • e₀
      map_add' := fun x y => by
        simp [add_smul]
      map_smul' := fun r x => by
        simp [smul_smul] }
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have h_inv : ∀ u ∈ U, T u ∈ U := by
    intro u _
    exact Submodule.smul_mem U (u 1) (Submodule.subset_span (Set.mem_singleton e₀))
  have h_not_orth_inv : ¬ (∀ w ∈ Uᗮ, T w ∈ Uᗮ) := by
    intro h_orth_inv
    have he1_orth : e₁ ∈ Uᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      simp [e₀, e₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have h_Te1_orth : T e₁ ∈ Uᗮ := h_orth_inv e₁ he1_orth
    have he0_mem : e₀ ∈ U := Submodule.subset_span (Set.mem_singleton e₀)
    have h_inner_zero : inner ℝ e₀ (T e₁) = 0 :=
      (Submodule.mem_orthogonal U (T e₁)).mp h_Te1_orth e₀ he0_mem
    have h_inner_one : inner ℝ e₀ (T e₁) = 1 := by
      have h_Te1 : T e₁ = e₀ := by
        change (e₁ 1) • e₀ = e₀
        simp [e₁]
      rw [h_Te1]
      simp [e₀]
    linarith
  exact ⟨T, U, h_inv, h_not_orth_inv⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (U : Submodule 𝕜 V)
    (h_sa : LinearMap.adjoint T = T)
    (h_inv : ∀ u ∈ U, T u ∈ U) : True := by
  have _ := (T, U)
  have _ := h_sa
  have _ := h_inv
  fail_if_success
    (have _ : ¬ (∃ h_orth_inv : ∀ w ∈ Uᗮ, T w ∈ Uᗮ,
        LinearMap.adjoint (T.restrict h_inv) = T.restrict h_inv ∧
        LinearMap.adjoint (T.restrict h_orth_inv) = T.restrict h_orth_inv) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ h_orth_inv : ∀ w ∈ Uᗮ, T w ∈ Uᗮ,
        LinearMap.adjoint (T.restrict h_inv) = T.restrict h_inv ∧
        LinearMap.adjoint (T.restrict h_orth_inv) = T.restrict h_orth_inv) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.invariant_subspace_reduction_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_subspace_reduction_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
