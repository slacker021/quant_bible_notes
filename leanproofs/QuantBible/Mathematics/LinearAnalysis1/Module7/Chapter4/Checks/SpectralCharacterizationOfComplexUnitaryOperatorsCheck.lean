import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.SpectralCharacterizationOfComplexUnitaryOperators

/-!
# Audit File for: SpectralCharacterizationOfComplexUnitaryOperators
# Markdown Proof: [[Proof of Spectral Characterization of Complex Unitary Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the unit-modulus requirement `‖lam i‖ = 1` on eigenvalues and exhibits
-- a diagonal operator on `ℂ²` (namely `2 • id`) that possesses an orthonormal
-- eigenbasis yet is not unitary.
/--
Demonstrates that removing the unit-modulus premise on the eigenvalues admits a
concrete operator with an orthonormal eigenbasis that fails to be unitary.
-/
lemma spectral_characterization_sensitivity_counterexample :
    ∃ (S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
      (lam : Fin 2 → ℂ),
      (∀ i, S (e i) = lam i • e i) ∧
      ¬ (LinearMap.adjoint S ∘ₗ S = LinearMap.id ∧ S ∘ₗ LinearMap.adjoint S = LinearMap.id) := by
  let e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • LinearMap.id
  refine ⟨S, e, fun _ => 2, fun i => rfl, ?_⟩
  rintro ⟨h_left, _⟩
  have h0 := congr_arg (fun f => f (e 0)) h_left
  have h_adj : LinearMap.adjoint S (e 0) = (2 : ℂ) • e 0 := by
    apply e.repr.injective
    ext j
    rw [e.repr_apply_apply, e.repr_apply_apply]
    calc
      inner ℂ (e j) (LinearMap.adjoint S (e 0)) = inner ℂ (S (e j)) (e 0) := by
        rw [LinearMap.adjoint_inner_right]
      _ = inner ℂ ((2 : ℂ) • e j) (e 0) := rfl
      _ = (2 : ℂ) * inner ℂ (e j) (e 0) := by rw [inner_smul_left]; norm_num
      _ = inner ℂ (e j) ((2 : ℂ) • e 0) := by rw [inner_smul_right]
  have h_lhs : (LinearMap.adjoint S ∘ₗ S) (e 0) = (4 : ℂ) • e 0 := by
    change LinearMap.adjoint S ((2 : ℂ) • e 0) = (4 : ℂ) • e 0
    rw [map_smul, h_adj, smul_smul]
    norm_num
  rw [h_lhs, LinearMap.id_apply] at h0
  have h_sub : (3 : ℂ) • e 0 = 0 := by
    have : ((4 : ℂ) - 1) • e 0 = 0 := by rw [sub_smul, one_smul, h0, sub_self]
    norm_num at this
    exact this
  rcases smul_eq_zero.mp h_sub with h1 | h2
  · norm_num at h1
  · have := e.orthonormal.1 0
    rw [h2, norm_zero] at this
    norm_num at this

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V]
    (S : V →ₗ[ℂ] V)
    (h_u : LinearMap.adjoint S ∘ₗ S = LinearMap.id ∧ S ∘ₗ LinearMap.adjoint S = LinearMap.id) :
    True := by
  have _ := h_u
  fail_if_success
    (have _ : ¬ ∃ (e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
        (lam : Fin (Module.finrank ℂ V) → ℂ),
        (∀ i, S (e i) = lam i • e i) ∧ (∀ i, ‖lam i‖ = 1) := by aesop)
  fail_if_success
    (have _ : ¬ ∃ (e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V)
        (lam : Fin (Module.finrank ℂ V) → ℂ),
        (∀ i, S (e i) = lam i • e i) ∧ (∀ i, ‖lam i‖ = 1) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.spectral_characterization_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms spectral_characterization_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
