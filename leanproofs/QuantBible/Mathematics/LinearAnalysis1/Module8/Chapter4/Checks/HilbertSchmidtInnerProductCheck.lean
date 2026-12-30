import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.HilbertSchmidtInnerProduct

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.HilbertSchmidtInnerProduct
# Markdown Proof: [[Proof of Hilbert-Schmidt Inner Product and Trace Representation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that removing the unitarity hypothesis `hU : U* U = id` from
-- `hilbert_schmidt_unitary_invariant` admits concrete operators `T, U, W` on
-- `EuclideanSpace ℂ (Fin 2)` (with `W = id` unitary) for which
-- `hilbertSchmidtNorm (U ∘ T ∘ W) ≠ hilbertSchmidtNorm T`.
/--
Demonstrates that dropping the left-unitarity premise admits a concrete
counterexample where the Hilbert-Schmidt norm is not preserved.
-/
lemma hilbert_schmidt_unitary_sensitivity_counterexample :
    ∃ (T U W : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      W.comp (LinearMap.adjoint W) = LinearMap.id ∧
      (LinearMap.adjoint U).comp U ≠ LinearMap.id ∧
      hilbertSchmidtNorm (U.comp (T.comp W)) ≠ hilbertSchmidtNorm T := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := LinearMap.id
  let U : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := (0 : _ →ₗ[ℂ] _)
  let W : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := LinearMap.id
  refine ⟨T, U, W, ?_, ?_, ?_⟩
  · simp [W]
  · intro h
    have h0 : ((LinearMap.adjoint U).comp U) (EuclideanSpace.single 0 (1 : ℂ)) =
        (LinearMap.id : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
          (EuclideanSpace.single 0 (1 : ℂ)) := by
      rw [h]
    have := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h0
    simp [U] at this
  · have h_lhs : hilbertSchmidtNorm (U.comp (T.comp W)) = 0 := by
      simp [U, hilbertSchmidtNorm, hilbertSchmidtInner]
    have h_rhs : hilbertSchmidtNorm T = Real.sqrt 2 := by
      simp [T, hilbertSchmidtNorm, hilbertSchmidtInner, LinearMap.trace_id]
    rw [h_lhs, h_rhs]
    exact ne_of_lt (Real.sqrt_pos.mpr (by norm_num))

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (S T : V →ₗ[𝔽] V) : True := by
  have _ := (S, T)
  fail_if_success
    (have _ : ¬ (‖hilbertSchmidtInner S T‖ ≤ hilbertSchmidtNorm S * hilbertSchmidtNorm T) := by
      aesop)
  have _ := (S, T)
  fail_if_success
    (have _ : ¬ (‖hilbertSchmidtInner S T‖ ≤ hilbertSchmidtNorm S * hilbertSchmidtNorm T) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks.hilbert_schmidt_unitary_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_unitary_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks
