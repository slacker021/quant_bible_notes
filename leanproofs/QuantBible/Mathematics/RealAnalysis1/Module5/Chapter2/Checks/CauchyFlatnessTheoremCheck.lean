import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.CauchyFlatnessTheorem

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.CauchyFlatnessTheorem
# Markdown Proof: [[Proof of The Cauchy Flatness Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Shows that merely being smooth (`C^∞`) and vanishing to first order at `0`
-- (`f 0 = 0`, `f' 0 = 0`) does NOT imply all iterated derivatives vanish at `0`:
-- `g(x) = x^2` is smooth with `g(0) = g'(0) = 0`, yet `g''(0) = 2 ≠ 0`.
/--
Demonstrates that smoothness together with vanishing of the value and first derivative
at `0` is insufficient to guarantee flatness to all orders (`x ↦ x^2` has `g''(0) = 2 ≠ 0`).
-/
lemma cauchy_flatness_sensitivity_counterexample :
    ∃ (g : ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) g ∧
      g 0 = 0 ∧
      iteratedDeriv 1 g 0 = 0 ∧
      ¬ (∀ n : ℕ, iteratedDeriv n g 0 = 0) := by
  let g : ℝ → ℝ := fun x => x ^ 2
  refine ⟨g, contDiff_id.pow 2, by norm_num [g], ?_, ?_⟩
  · rw [iteratedDeriv_one]
    have h : HasDerivAt g (2 * 0) 0 := by
      simpa [g] using hasDerivAt_pow 2 (0 : ℝ)
    simpa using h.deriv
  · intro h_all
    have h2 : iteratedDeriv 2 g 0 = 0 := h_all 2
    have h_deriv1 : deriv g = fun x : ℝ => 2 * x := by
      funext x
      have h : HasDerivAt g (2 * x) x := by
        simpa [g] using hasDerivAt_pow 2 x
      exact h.deriv
    have h_val : iteratedDeriv 2 g 0 = 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, h_deriv1]
      have h : HasDerivAt (fun x : ℝ => 2 * x) 2 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
      exact h.deriv
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example : True := by
  fail_if_success
    (have _ : ¬ (ContDiff ℝ (⊤ : ℕ∞) cauchyFlat ∧
        ∀ n : ℕ, iteratedDeriv n cauchyFlat 0 = 0) := by tauto)
  fail_if_success
    (have _ : ¬ (ContDiff ℝ (⊤ : ℕ∞) cauchyFlat ∧
        ∀ n : ℕ, iteratedDeriv n cauchyFlat 0 = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.cauchy_flatness_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_flatness_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
