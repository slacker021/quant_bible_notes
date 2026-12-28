import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.IdentificationOfEigenvaluesWithZerosOfTheMinimalPolynomial

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2
  .IdentificationOfEigenvaluesWithZerosOfTheMinimalPolynomial
# Markdown Proof: [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (replacing `minpoly` with a
  non-minimal monic annihilating polynomial) and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the minimality requirement: for T = 0 on ℝ, p(X) = X * (X - 1) is a monic annihilating
-- polynomial with p(1) = 0, yet 1 is not an eigenvalue of T.
/--
Demonstrates that minimality of `minpoly` is essential: the zero operator on `ℝ` is annihilated
by the monic polynomial `p(X) = X * (X - 1)`, which has root `1`, yet `1` is not an eigenvalue.
-/
lemma identification_of_eigenvalues_sensitivity_counterexample :
    ∃ (T : ℝ →ₗ[ℝ] ℝ) (p : ℝ[X]) (lam : ℝ),
      p.Monic ∧
      aeval T p = 0 ∧
      p.eval lam = 0 ∧
      ¬ ∃ v : ℝ, v ≠ 0 ∧ T v = lam • v := by
  let T : ℝ →ₗ[ℝ] ℝ := 0
  let p : ℝ[X] := X * (X - C 1)
  refine ⟨T, p, 1, ?_, ?_, ?_, ?_⟩
  · exact monic_X.mul (monic_X_sub_C 1)
  · simp [T, p]
  · simp [p]
  · rintro ⟨v, hv_ne, hv_eig⟩
    simp [T] at hv_eig
    exact hv_ne hv_eig.symm

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (lam : 𝔽) : True := by
  have _ := (T, lam)
  fail_if_success
    (have _ : ¬ ((∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔ (minpoly 𝔽 T).eval lam = 0) := by aesop)
  fail_if_success
    (have _ : ¬ ((∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔ (minpoly 𝔽 T).eval lam = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
set_option linter.style.longLine false in
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks.identification_of_eigenvalues_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks.identification_of_eigenvalues_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.Checks
