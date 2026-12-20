import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.EulersFormulaHomomorphism

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.EulersFormulaHomomorphism
# Markdown Proof: [[Proof of Euler's Formula and Group Homomorphism of Exp]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the reality assumption `θ ∈ ℝ` (choosing `z = i`), showing that
-- `exp (i * z) = cos (z.re) + i * sin (z.re)` fails for general `z ∈ ℂ`.
/--
Demonstrates that removing the assumption that the argument is real admits `z = i`,
for which `exp (i * z) = exp (-1) ≠ 1 = cos (z.re) + i * sin (z.re)`.
-/
lemma eulers_formula_sensitivity_counterexample :
    ∃ z : ℂ,
      Complex.exp (Complex.I * z) ≠
        (Real.cos z.re : ℂ) + Complex.I * (Real.sin z.re : ℂ) := by
  refine ⟨Complex.I, ?_⟩
  simp only [Complex.I_mul_I, Complex.I_re, Real.cos_zero, Real.sin_zero,
    Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero]
  intro h
  have h1 : Real.exp (-1) = 1 := by
    have : (Real.exp (-1) : ℂ) = (1 : ℂ) := by
      simpa [Complex.ofReal_exp] using h
    exact_mod_cast this
  have h2 : (-1 : ℝ) = 0 := Real.exp_injective (by simpa [Real.exp_zero] using h1)
  norm_num at h2

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example (θ : ℝ) : True := by
  have _ : θ = θ := rfl
  fail_if_success
    (have _ : Complex.exp (Complex.I * (θ : ℂ)) ≠
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by aesop)
  fail_if_success
    (have _ : Complex.exp (Complex.I * (θ : ℂ)) ≠
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.Checks.eulers_formula_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulers_formula_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.Checks
