import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.PolynomialExpressibilityOfRoots

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.PolynomialExpressibilityOfRoots
# Markdown Proof:
  [[Proof of Polynomial Expressibility and Commutativity of Constructed Operator Roots]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks

open Polynomial Module.End

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the invertibility premise (`h_inv`: every eigenvalue is nonzero) and exhibits a concrete
-- non-invertible operator `T = 0` on `ℂ` with `S = id` where no polynomial `P` satisfies both
-- `P.eval 0 = 0` and `aeval T P = S`.
/--
Demonstrates that removing the invertibility premise allows a concrete operator `T = 0` and
`S = id` on `ℂ` for which no polynomial `P ∈ ℂ[X]` satisfies both `P.eval 0 = 0` and
`aeval T P = S`.
-/
lemma polynomial_expressibility_sensitivity_counterexample :
    ∃ (T S : Module.End ℂ ℂ),
      ¬ (∀ μ : ℂ, T.HasEigenvalue μ → μ ≠ 0) ∧
      ¬ (∃ P : ℂ[X], P.eval 0 = 0 ∧ aeval T P = S) := by
  let T : Module.End ℂ ℂ := 0
  let S : Module.End ℂ ℂ := LinearMap.id
  refine ⟨T, S, ?_, ?_⟩
  · push Not
    refine ⟨0, ?_, rfl⟩
    rw [Module.End.hasEigenvalue_iff]
    intro hbot
    have hmem : (1 : ℂ) ∈ T.eigenspace 0 := by
      simp [T, eigenspace]
    rw [hbot] at hmem
    exact one_ne_zero hmem
  · rintro ⟨P, hP0, hPT⟩
    have heval : aeval T P = P.eval 0 • (1 : Module.End ℂ ℂ) := by
      simp [T, Polynomial.aeval_def, Algebra.smul_def, Polynomial.coeff_zero_eq_eval_zero]
    rw [heval, hP0, zero_smul] at hPT
    have := LinearMap.congr_fun hPT 1
    simp [S] at this

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T S : Module.End ℂ V)
    (h_inv : ∀ μ : ℂ, T.HasEigenvalue μ → μ ≠ 0)
    (h_local : ∀ μ : ℂ, T.HasEigenvalue μ →
      ∃ q : ℂ[X], ∀ v ∈ maxGenEigenspace T μ, (aeval T q) v = S v) : True := by
  have _ := h_inv
  have _ := h_local
  fail_if_success
    (have _ : ¬ (∃ P : ℂ[X], P.eval 0 = 0 ∧ aeval T P = S) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ P : ℂ[X], P.eval 0 = 0 ∧ aeval T P = S) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks.polynomial_expressibility_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_expressibility_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks
