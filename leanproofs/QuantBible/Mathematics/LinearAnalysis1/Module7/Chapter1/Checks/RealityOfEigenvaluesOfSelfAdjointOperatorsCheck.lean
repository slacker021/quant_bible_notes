import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.RealityOfEigenvaluesOfSelfAdjointOperators

/-!
# Audit File for: RealityOfEigenvaluesOfSelfAdjointOperators
# Markdown Proof: [[Proof of Reality of Eigenvalues of Self-Adjoint Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the self-adjointness premise `h_sa : T = LinearMap.adjoint T` and exhibits
-- multiplication by `i` on `ℂ¹`, which has the non-real eigenvalue `i`.
/--
Demonstrates that removing the self-adjointness hypothesis admits a linear operator on `ℂ¹`
with a nonzero eigenvector whose eigenvalue is not equal to its complex conjugate.
-/
lemma reality_of_eigenvalues_of_self_adjoint_operators_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1))
      (lam : ℂ)
      (v : EuclideanSpace ℂ (Fin 1)),
      v ≠ 0 ∧
      T v = lam • v ∧
      starRingEnd ℂ lam ≠ lam := by
  let T : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 1) :=
    Complex.I • LinearMap.id
  let v : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 ![1]
  refine ⟨T, Complex.I, v, ?_, ?_, ?_⟩
  · intro hv
    have h0 := congrArg (fun z : EuclideanSpace ℂ (Fin 1) => z 0) hv
    simp [v] at h0
  · simp [T]
  · simp only [Complex.conj_I]
    intro h
    have him := congrArg Complex.im h
    norm_num at him

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (lam : 𝕜)
    (v : V)
    (h_sa : T = LinearMap.adjoint T)
    (h_ne : v ≠ 0)
    (h_eig : T v = lam • v) : True := by
  have _ : (T = LinearMap.adjoint T) ∧ (v ≠ 0) ∧ (T v = lam • v) := ⟨h_sa, h_ne, h_eig⟩
  fail_if_success
    (have _ : starRingEnd 𝕜 lam ≠ lam := by assumption)
  fail_if_success
    (have _ : starRingEnd 𝕜 lam ≠ lam := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.reality_of_eigenvalues_of_self_adjoint_operators_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reality_of_eigenvalues_of_self_adjoint_operators_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
