import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.ZeroOperatorEquivalenceAdjointGram

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.ZeroOperatorEquivalenceAdjointGram
# Markdown Proof: [[Proof of Zero-Operator Equivalence for the Adjoint and Gram Products]]
# Purpose: Kernel-checked non-degeneracy check and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Concrete Non-Zero Operator Verification
-- Confirms that a nonzero operator violates the vanishing property, showing
-- the theorem is not satisfied trivially by every operator on the space.
/--
Exhibits a concrete nonzero linear operator on `EuclideanSpace ℝ (Fin 2)` for
which `T`, `T*`, `T*T`, and `TT*` are all nonzero.
-/
lemma zero_operator_equivalence_non_trivial_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧ LinearMap.adjoint T ≠ 0 ∧
      LinearMap.adjoint T ∘ₗ T ≠ 0 ∧ T ∘ₗ LinearMap.adjoint T ≠ 0 := by
  refine ⟨LinearMap.id, ?_, ?_, ?_, ?_⟩
  · intro h_id
    have h_eval := congrArg (fun f => f (EuclideanSpace.single 0 (1 : ℝ))) h_id
    simp at h_eval
  · intro h_adj
    have h_zero := (zero_operator_equivalence_adjoint_gram
      (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))).1.mpr h_adj
    have h_eval := congrArg (fun f => f (EuclideanSpace.single 0 (1 : ℝ))) h_zero
    simp at h_eval
  · intro h_gram
    have h_equiv := zero_operator_equivalence_adjoint_gram
      (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    have h_zero := h_equiv.1.mpr (h_equiv.2.1.mpr h_gram)
    have h_eval := congrArg (fun f => f (EuclideanSpace.single 0 (1 : ℝ))) h_zero
    simp at h_eval
  · intro h_tt
    have h_equiv := zero_operator_equivalence_adjoint_gram
      (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    have h_zero := h_equiv.1.mpr (h_equiv.2.1.mpr (h_equiv.2.2.mpr h_tt))
    have h_eval := congrArg (fun f => f (EuclideanSpace.single 0 (1 : ℝ))) h_zero
    simp at h_eval

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ ((T = 0 ↔ LinearMap.adjoint T = 0) ∧
      (LinearMap.adjoint T = 0 ↔ LinearMap.adjoint T ∘ₗ T = 0) ∧
      (LinearMap.adjoint T ∘ₗ T = 0 ↔ T ∘ₗ LinearMap.adjoint T = 0)) := by aesop)
  fail_if_success
    (have _ : ¬ ((T = 0 ↔ LinearMap.adjoint T = 0) ∧
      (LinearMap.adjoint T = 0 ↔ LinearMap.adjoint T ∘ₗ T = 0) ∧
      (LinearMap.adjoint T ∘ₗ T = 0 ↔ T ∘ₗ LinearMap.adjoint T = 0)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.zero_operator_equivalence_non_trivial_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_operator_equivalence_non_trivial_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
