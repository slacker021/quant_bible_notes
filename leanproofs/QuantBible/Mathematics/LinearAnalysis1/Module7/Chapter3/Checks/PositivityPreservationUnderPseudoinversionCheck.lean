import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.PositivityPreservationUnderPseudoinversion

/-!
# Audit File for: PositivityPreservationUnderPseudoinversion
# Markdown Proof: [[Proof of Positivity Preservation under Pseudoinversion.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the Moore-Penrose pseudoinverse hypothesis `h_mp` and exhibits a positive
-- operator `T = I` paired with `S = -I` which is not positive.
/--
Demonstrates that removing the Moore-Penrose pseudoinverse hypothesis allows a
positive operator `T` to be paired with a non-positive operator `S` on
`EuclideanSpace ℝ (Fin 2)`.
-/
lemma positivity_preservation_under_pseudoinversion_sensitivity_counterexample :
    ∃ (T S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (T.IsSymmetric ∧ ∀ x, 0 ≤ RCLike.re (inner ℝ (T x) x)) ∧
      ¬ (S.IsSymmetric ∧ ∀ x, 0 ≤ RCLike.re (inner ℝ (S x) x)) := by
  refine ⟨LinearMap.id, -LinearMap.id, ?_, ?_⟩
  · constructor
    · intro x y
      rfl
    · intro x
      simp only [LinearMap.id_apply, RCLike.re_to_real]
      exact real_inner_self_nonneg
  · rintro ⟨_, h_pos_s⟩
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have h_val := h_pos_s e0
    simp only [LinearMap.neg_apply, LinearMap.id_apply, inner_neg_left,
      RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial, e0] at h_val
    norm_num at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T S : V →ₗ[𝕜] V)
    (h_mp : IsMoorePenrosePseudoinverse T S) : True := by
  have _ := h_mp
  fail_if_success
    (have _ : ¬ ((T.IsSymmetric ∧ ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) ↔
        (S.IsSymmetric ∧ ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (S x) x))) := by aesop)
  fail_if_success
    (have _ : ¬ ((T.IsSymmetric ∧ ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) ↔
        (S.IsSymmetric ∧ ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (S x) x))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.positivity_preservation_under_pseudoinversion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positivity_preservation_under_pseudoinversion_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
