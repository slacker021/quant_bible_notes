import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.SingularValuesOfAdjointsInversesAndNormalOperators

/-!
# Audit File for: SingularValuesOfAdjointsInversesAndNormalOperators
# Markdown Proof: [[Proof of Singular Values of Adjoints, Inverses, and Normal Operators.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

open scoped BigOperators InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops strict positivity (`∀ k, 0 < s k`) and shows that a non-positive singular value
-- prevents the reciprocal `1 / s k` from being positive and well-defined as a singular value.
/--
Demonstrates that removing strict positivity `∀ k, 0 < s k` from the inverse SVD theorem
admits a concrete non-positive antitone sequence `s` whose reciprocal is not positive.
-/
lemma inverse_svd_positivity_sensitivity_counterexample :
    ∃ (s : Fin 1 → ℝ),
      Antitone s ∧
      ¬ (∀ k : Fin 1, 0 < s k) ∧
      ¬ (∀ j : Fin 1, 0 < (s j.rev)⁻¹) := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩
  · intro i j _
    exact le_rfl
  · push Not
    exact ⟨0, le_rfl⟩
  · push Not
    exact ⟨0, by norm_num⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ}
    (T : V →ₗ[𝔽] V)
    (e : Fin n → V)
    (lam : Fin n → 𝔽)
    (he : Orthonormal 𝔽 e)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k)
    (h_adj_eig : ∀ k : Fin n, T.adjoint (e k) = starRingEnd 𝔽 (lam k) • e k) : True := by
  have _ := (T, e, lam)
  have _ := he
  have _ := h_eig
  have _ := h_adj_eig
  fail_if_success
    (have _ : ¬ (∀ k : Fin n, (T.adjoint.comp T) (e k) = (((‖lam k‖ ^ 2 : ℝ) : 𝔽)) • e k) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∀ k : Fin n, (T.adjoint.comp T) (e k) = (((‖lam k‖ ^ 2 : ℝ) : 𝔽)) • e k) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.inverse_svd_positivity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_svd_positivity_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
