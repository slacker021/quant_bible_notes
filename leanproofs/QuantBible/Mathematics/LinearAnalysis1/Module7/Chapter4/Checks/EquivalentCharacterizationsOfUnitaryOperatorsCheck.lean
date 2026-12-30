import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.EquivalentCharacterizationsOfUnitaryOperators

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.EquivalentCharacterizationsOfUnitaryOperators
# Markdown Proof: [[Proof of Equivalent Characterizations of Unitary Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

open LinearMap

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the norm-preservation hypothesis allows a bijective linear
operator (`2 • id`) on `EuclideanSpace ℝ (Fin 2)` that fails to satisfy `S^* S = id`.
-/
lemma equivalent_characterizations_of_unitary_operators_sensitivity_counterexample :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      Function.Bijective S ∧
      adjoint S ∘ₗ S ≠ LinearMap.id := by
  refine ⟨(2 : ℝ) • LinearMap.id, ?_, ?_⟩
  · constructor
    · intro u v h_eq
      change (2 : ℝ) • u = (2 : ℝ) • v at h_eq
      exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (2 : ℝ) ≠ 0) h_eq
    · intro v
      refine ⟨(2⁻¹ : ℝ) • v, ?_⟩
      change (2 : ℝ) • ((2⁻¹ : ℝ) • v) = v
      rw [smul_smul]
      norm_num
  · intro h_eq
    have h_v := congr_arg (fun T => T (EuclideanSpace.single 0 1)) h_eq
    have h_adj : adjoint ((2 : ℝ) • LinearMap.id :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
        (2 : ℝ) • LinearMap.id := by
      simp
    rw [h_adj] at h_v
    have h0 := congr_fun (congr_arg WithLp.ofLp h_v) 0
    simp at h0
    norm_num at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι 𝕜 V)
    (S : V →ₗ[𝕜] V) : True := by
  have _ := (b, S)
  fail_if_success
    (have _ : ¬ (Function.Bijective S ∧ ∀ v : V, ‖S v‖ = ‖v‖ →
        adjoint S ∘ₗ S = LinearMap.id) := by aesop)
  fail_if_success
    (have _ : ¬ (Function.Bijective S ∧ ∀ v : V, ‖S v‖ = ‖v‖ →
        adjoint S ∘ₗ S = LinearMap.id) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.equivalent_characterizations_of_unitary_operators_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_unitary_operators_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
