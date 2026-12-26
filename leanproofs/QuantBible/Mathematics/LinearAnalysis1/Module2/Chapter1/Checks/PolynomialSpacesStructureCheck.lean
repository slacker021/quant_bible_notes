import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.PolynomialSpacesStructure

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.PolynomialSpacesStructure
# Markdown Proof: [[Proof of Structure and Dimensionality of Polynomial Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping `[Infinite 𝔽]` breaks `zero_polynomial_coeffs_eq_zero`:
-- over the finite field `ZMod 2`, the polynomial `x + x^2` vanishes identically on all
-- elements of `ZMod 2`, yet its coefficients are not all zero.
/--
Shows that over the finite field `ZMod 2`, the non-trivial polynomial `x + x^2` evaluates to
`0` at every element, demonstrating that the `[Infinite 𝔽]` hypothesis in
`zero_polynomial_coeffs_eq_zero` cannot be dropped.
-/
lemma zero_polynomial_finite_field_counterexample :
    ∃ a : ℕ → ZMod 2,
      (∀ z : ZMod 2, ∑ k ∈ Finset.range 3, a k * z ^ k = 0) ∧
      ∃ k ≤ 2, a k ≠ 0 := by
  refine ⟨fun k => if k = 1 ∨ k = 2 then 1 else 0, ?_, 1, by norm_num, by decide⟩
  intro z
  fin_cases z <;> simp [Finset.sum_range_succ] <;> decide

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (m : ℕ)
    (a : ℕ → ℝ)
    (h_zero : ∀ x : ℝ, ∑ k ∈ Finset.range (m + 1), a k * x ^ k = 0) : True := by
  have _ := m
  have _ := a
  have _ := h_zero
  fail_if_success
    (have _ : ¬ (∀ k ≤ m, a k = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ k ≤ m, a k = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks.zero_polynomial_finite_field_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_polynomial_finite_field_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks
