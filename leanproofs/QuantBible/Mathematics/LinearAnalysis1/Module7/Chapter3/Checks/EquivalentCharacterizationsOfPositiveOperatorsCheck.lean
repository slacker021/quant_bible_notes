import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.EquivalentCharacterizationsOfPositiveOperators

/-!
# Audit File for: EquivalentCharacterizationsOfPositiveOperators
# Markdown Proof: [[Proof of Equivalent Characterizations of Positive Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that self-adjointness alone does not imply positivity or
nonnegative eigenvalues: the negation operator `-id` on `EuclideanSpace ℝ (Fin 1)`
is self-adjoint yet has a strictly negative quadratic form at `e₀`.
-/
lemma equivalent_characterizations_of_positive_operators_sensitivity_counterexample :
    ∃ T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1),
      T.IsSymmetric ∧
      ¬ (∀ v : EuclideanSpace ℝ (Fin 1), 0 ≤ RCLike.re (inner ℝ (T v) v)) := by
  refine ⟨-LinearMap.id, ?_, ?_⟩
  · intro u v
    simp [inner_neg_left, inner_neg_right]
  · intro h_pos
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have h_val : 0 ≤ RCLike.re (inner ℝ ((-LinearMap.id : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 1)) e0) e0) := h_pos e0
    simp only [LinearMap.neg_apply, LinearMap.id_apply, inner_neg_left,
      real_inner_self_eq_norm_sq, RCLike.re_to_real] at h_val
    have h_norm : ‖e0‖ = 1 := by
      simp [e0, EuclideanSpace.norm_eq]
    rw [h_norm] at h_val
    norm_num at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 V : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_sym : T.IsSymmetric)
    (h_nonneg : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)) : True := by
  have _ := And.intro h_sym h_nonneg
  fail_if_success
    (have _ : ¬ (∃ R : V →ₗ[𝕜] V, LinearMap.adjoint R ∘ₗ R = T) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ R : V →ₗ[𝕜] V, LinearMap.adjoint R ∘ₗ R = T) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.equivalent_characterizations_of_positive_operators_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_positive_operators_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
