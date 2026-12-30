import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.ComplexQuadraticFormCharacterizationOfSelfAdjointness

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.ComplexQuadraticFormCharacterizationOfSelfAdjointness
# Markdown Proof: [[Proof of Complex Quadratic-Form Characterization of Self-Adjointness]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

open LinearMap
open scoped InnerProductSpace ComplexConjugate

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that removing the real quadratic-form assumption allows a
-- non-self-adjoint operator on `ℂ` (multiplication by `i`).
/--
Exhibits a concrete linear operator on the nonzero finite-dimensional complex
inner product space `ℂ` whose quadratic form is not real-valued everywhere and
which is therefore not self-adjoint.
-/
lemma self_adjoint_real_quadratic_form_sensitivity_counterexample :
    ∃ T : ℂ →ₗ[ℂ] ℂ,
      (¬ ∀ v : ℂ, ∃ r : ℝ, inner ℂ (T v) v = (r : ℂ)) ∧
      T ≠ adjoint T := by
  let T : ℂ →ₗ[ℂ] ℂ := Complex.I • LinearMap.id
  have h_not_real : ¬ ∀ v : ℂ, ∃ r : ℝ, inner ℂ (T v) v = (r : ℂ) := by
    intro h
    rcases h 1 with ⟨r, hr⟩
    have h_im := congr_arg Complex.im hr
    simp [T] at h_im
  have h_not_sa : T ≠ adjoint T := by
    intro h_sa
    exact h_not_real ((self_adjoint_iff_inner_map_self_real T).mp h_sa)
  exact ⟨T, h_not_real, h_not_sa⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V]
    (T : V →ₗ[ℂ] V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (T = adjoint T ↔ ∀ v : V, ∃ r : ℝ, inner ℂ (T v) v = (r : ℂ)) := by aesop)
  fail_if_success
    (have _ : ¬ (T = adjoint T ↔ ∀ v : V, ∃ r : ℝ, inner ℂ (T v) v = (r : ℂ)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.self_adjoint_real_quadratic_form_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_real_quadratic_form_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
