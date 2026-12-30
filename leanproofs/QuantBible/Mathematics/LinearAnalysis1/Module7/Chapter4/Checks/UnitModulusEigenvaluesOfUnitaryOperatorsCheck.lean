import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.UnitModulusEigenvaluesOfUnitaryOperators

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.UnitModulusEigenvaluesOfUnitaryOperators
# Markdown Proof: [[Proof of Unit-Modulus Eigenvalues of Unitary Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the unitary premise and exhibits the scaling operator `S = 2 • id` on `ℂ²`,
-- which has eigenvalue `λ = 2` with `‖λ‖ = 2 ≠ 1`.
/--
Demonstrates that removing the unitary premise admits a linear operator on `ℂ²`
with a nonzero eigenvector whose eigenvalue does not have unit modulus.
-/
lemma unit_modulus_eigenvalues_sensitivity_counterexample :
    ∃ (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (lam : ℂ),
      (∃ v : EuclideanSpace ℂ (Fin 2), v ≠ 0 ∧ S v = lam • v) ∧
      ‖lam‖ ≠ 1 := by
  let S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • LinearMap.id
  let v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  have hv_ne : v ≠ 0 := by
    intro hv
    have h0 : v 0 = 0 := by rw [hv]; rfl
    simp [v] at h0
  have hv_eq : S v = (2 : ℂ) • v := by
    simp [S]
  have h_norm_ne : ‖(2 : ℂ)‖ ≠ 1 := by
    norm_num
  exact ⟨S, 2, ⟨v, hv_ne, hv_eq⟩, h_norm_ne⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    (S : V →ₗ[𝔽] V)
    (lam : 𝔽)
    (h_unitary_left : LinearMap.adjoint S ∘ₗ S = LinearMap.id)
    (h_unitary_right : S ∘ₗ LinearMap.adjoint S = LinearMap.id)
    (h_eig : ∃ v : V, v ≠ 0 ∧ S v = lam • v) : True := by
  have _ := h_unitary_left
  have _ := h_unitary_right
  have _ := h_eig
  fail_if_success
    (have _ : ‖lam‖ ≠ 1 := by aesop)
  fail_if_success
    (have _ : ‖lam‖ ≠ 1 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.unit_modulus_eigenvalues_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unit_modulus_eigenvalues_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
