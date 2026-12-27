import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.CenterOfTheOperatorAlgebra

/-!
# Audit File for: CenterOfTheOperatorAlgebra
# Markdown Proof: [[Proof of Center of the Operator Algebra]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the universal commutation hypothesis and exhibits a concrete linear operator
-- on ℝ² that is not a scalar multiple of the identity operator.
/--
Demonstrates that without the universal commutation premise, a linear operator
on `ℝ²` need not be a scalar multiple of the identity operator.
-/
lemma center_of_the_operator_algebra_sensitivity_counterexample :
    ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      ¬ (∀ S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), S.comp T = T.comp S) ∧
      ¬ (∃ c : ℝ, T = c • LinearMap.id) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i => if i = 0 then v 0 else 0
      map_add' := by
        intro x y
        ext i
        by_cases h : i = 0 <;> simp [h]
      map_smul' := by
        intro r x
        ext i
        by_cases h : i = 0 <;> simp [h] }
  have h_not_scalar : ¬ (∃ c : ℝ, T = c • LinearMap.id) := by
    rintro ⟨c, hc⟩
    have h_e0 := LinearMap.congr_fun hc (Pi.single 0 (1 : ℝ))
    have h_e1 := LinearMap.congr_fun hc (Pi.single 1 (1 : ℝ))
    have hc1 : (1 : ℝ) = c * 1 := by
      have := congrFun h_e0 0
      simpa [T] using this
    have hc0 : (0 : ℝ) = c * 1 := by
      have := congrFun h_e1 1
      simpa [T] using this
    linarith
  refine ⟨T, ?_, h_not_scalar⟩
  intro h_comm
  exact h_not_scalar ((center_of_the_operator_algebra T).mp h_comm)

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V)
    (h_comm : ∀ S : V →ₗ[K] V, S.comp T = T.comp S) : True := by
  have _ := h_comm
  fail_if_success
    (have _ : ¬ (∃ c : K, T = c • LinearMap.id) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ c : K, T = c • LinearMap.id) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks.center_of_the_operator_algebra_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms center_of_the_operator_algebra_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks
