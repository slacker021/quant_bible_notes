import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.ComplexQuadraticFormVanishingCriterion

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module7.Chapter1.ComplexQuadraticFormVanishingCriterion
# Markdown Proof: [[Proof of Complex Quadratic-Form Vanishing Criterion]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Replaces the complex scalar field `ℂ` with the real scalar field `ℝ`.
-- On `ℝ²`, a 90-degree rotation `R(x, y) = (-y, x)` satisfies `inner ℝ (R v) v = 0`
-- for all `v ∈ ℝ²`, yet `R ≠ 0`.
/--
Demonstrates that replacing the complex base field `ℂ` with `ℝ` admits a
nonzero linear operator on `ℝ²` whose quadratic form vanishes identically.
-/
lemma real_quadratic_form_vanishing_counterexample :
    ∃ (R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ (R v) v = 0) ∧ R ≠ 0 := by
  let R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(v 1) else v 0)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  refine ⟨R, ?_, ?_⟩
  · intro v
    simp [R, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  · intro hR
    let e0 : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)
    have h0 : R e0 = 0 := by
      rw [hR]
      rfl
    have h1 : (R e0) 1 = 0 := by
      rw [h0]
      simp
    simp [R, e0] at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    (T : V →ₗ[ℂ] V)
    (h_quad : ∀ v : V, inner ℂ (T v) v = 0) : True := by
  have _ := h_quad
  fail_if_success
    (have _ : T ≠ 0 := by aesop)
  fail_if_success
    (have _ : T ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module7.Chapter1.Checks.real_quadratic_form_vanishing_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_quadratic_form_vanishing_counterexample

end QuantBible.LinearAnalysis1.Module7.Chapter1.Checks
