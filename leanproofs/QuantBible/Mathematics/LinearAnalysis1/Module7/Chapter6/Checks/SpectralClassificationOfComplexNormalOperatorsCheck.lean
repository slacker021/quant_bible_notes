import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.SpectralClassificationOfComplexNormalOperators

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.SpectralClassificationOfComplexNormalOperators
# Markdown Proof: [[Proof of Spectral Classification of Complex Normal Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

open scoped ComplexOrder InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the normality condition (or the eigenvalue condition `lam k ≠ 0`) and
-- exhibits a concrete normal operator on `ℂ²` with a zero eigenvalue that is
-- not invertible.
/--
Demonstrates that removing the nonzero-eigenvalue premise from Row 1 admits a
concrete normal operator on `ℂ²` (the zero operator) that fails injectivity.
-/
lemma spectral_classification_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
      (lam : Fin 2 → ℂ),
      LinearMap.adjoint T * T = T * LinearMap.adjoint T ∧
      (∀ k : Fin 2, T (e k) = lam k • e k) ∧
      ¬ Function.Injective T := by
  let e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := 0
  have h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T := by
    simp [T]
  have h_eig : ∀ k : Fin 2, T (e k) = (0 : ℂ) • e k := by
    intro k
    simp [T]
  refine ⟨T, e, fun _ => 0, h_normal, h_eig, ?_⟩
  rw [spectral_classification_invertible T e (fun _ => 0) h_normal h_eig]
  push Not
  exact ⟨0, rfl⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ}
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (lam : Fin n → ℂ)
    (h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k) : True := by
  have _ := And.intro h_normal h_eig
  fail_if_success
    (have _ : ¬ (LinearMap.adjoint T = T ↔ ∀ k : Fin n, starRingEnd ℂ (lam k) = lam k) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.adjoint T * T = LinearMap.id ↔ ∀ k : Fin n, ‖lam k‖ = 1) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.spectral_classification_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_classification_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
