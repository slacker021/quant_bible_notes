import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.InvariantSubspaceComplementarityAdjoint

/-!
# Audit File for: InvariantSubspaceComplementarityAdjoint
# Module: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.InvariantSubspaceComplementarityAdjoint
# Markdown Proof: [[Proof of Invariant Subspace Complementarity under the Adjoint]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Hypothesis-Sensitivity Counterexample
-- Shows that without `T`-invariance of `U`, `Uᗮ` need not be `T*`-invariant.
/--
Exhibits a linear operator `T` on `EuclideanSpace ℝ (Fin 2)` and a subspace `U = span {e₀}`
that is not `T`-invariant, showing that `T`-invariance is non-trivial and cannot be dropped
from the equivalence.
-/
lemma invariant_subspace_complementarity_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (U : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      ¬ (∀ u ∈ U, T u ∈ U) ∧
      ¬ (∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => x 0 • e₁
      map_add' := fun x y => by
        simp only [PiLp.add_apply, add_smul]
      map_smul' := fun r x => by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul] }
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  have h_not_inv : ¬ (∀ u ∈ U, T u ∈ U) := by
    intro h_inv
    have he0_mem : e₀ ∈ U := Submodule.subset_span (Set.mem_singleton e₀)
    have h_te0 : T e₀ ∈ U := h_inv e₀ he0_mem
    rw [Submodule.mem_span_singleton] at h_te0
    rcases h_te0 with ⟨r, hr⟩
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hr
    change (r • e₀) 1 = ((e₀ 0) • e₁) 1 at h1
    simp [e₀, e₁] at h1
  have h_not_adj : ¬ (∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ) := by
    intro h_adj
    exact h_not_inv ((invariant_subspace_complementarity_adjoint T U).mpr h_adj)
  exact ⟨T, U, h_not_inv, h_not_adj⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (U : Submodule 𝕜 V) : True := by
  have _ := (T, U)
  fail_if_success
    (have _ : ¬ ((∀ u ∈ U, T u ∈ U) ↔ (∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ)) := by aesop)
  fail_if_success
    (have _ : ¬ ((∀ u ∈ U, T u ∈ U) ↔ (∀ w ∈ Uᗮ, LinearMap.adjoint T w ∈ Uᗮ)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.invariant_subspace_complementarity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariant_subspace_complementarity_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
