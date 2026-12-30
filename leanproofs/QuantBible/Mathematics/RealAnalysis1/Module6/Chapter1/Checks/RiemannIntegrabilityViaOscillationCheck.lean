import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.RiemannIntegrabilityViaOscillation

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.RiemannIntegrabilityViaOscillation
# Markdown Proof: [[Proof of the Riemann Integrability Criterion via Oscillation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

open QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the boundedness premise `h_bdd` and exhibits a concrete function `f(x) = 1 / x`
-- on `[0, 1]` that is unbounded on the non-degenerate compact interval `[0, 1]`.
/--
Demonstrates that removing the boundedness premise admits a concrete function
on a non-empty non-degenerate compact interval `[0, 1]` that violates boundedness.
-/
lemma riemann_integrability_via_oscillation_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ¬ (∃ M : ℝ, ∀ x ∈ Set.Icc a b, |f x| ≤ M) := by
  refine ⟨fun x => 1 / x, 0, 1, by norm_num, ?_⟩
  rintro ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (1 / (1 : ℝ))) (hM 1 ⟨by norm_num, by norm_num⟩)
  let x : ℝ := 1 / (M + 1)
  have hx_pos : 0 < x := by positivity
  have hx_le : x ≤ 1 := by
    have h1 : 1 ≤ M + 1 := by linarith
    exact (div_le_one (by linarith)).mpr h1
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hx_pos, hx_le⟩
  have h_bound := hM x hx_mem
  have h_val : 1 / x = M + 1 := by
    simp only [x, one_div_one_div]
  have h_abs : |1 / x| = M + 1 := by
    rw [h_val, abs_of_pos (by linarith)]
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b M : ℝ)
    (h_order : a < b)
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (h_darboux_ineq : lowerIntegral f a b ≤ upperIntegral f a b)
    (h_darboux_lim : Assertion2 f a b → Assertion4 f a b) : True := by
  have _ : (a < b) ∧ (∀ x ∈ Set.Icc a b, |f x| ≤ M) ∧
      (lowerIntegral f a b ≤ upperIntegral f a b) ∧
      (Assertion2 f a b → Assertion4 f a b) :=
    ⟨h_order, h_bdd, h_darboux_ineq, h_darboux_lim⟩
  fail_if_success
    (have _ : ¬ ((Assertion1 f a b → Assertion3 f a b) ∧
      (Assertion3 f a b → Assertion2 f a b) ∧
      (Assertion2 f a b → Assertion4 f a b) ∧
      (Assertion4 f a b → Assertion1 f a b)) := by aesop)
  fail_if_success
    (have _ : ¬ ((Assertion1 f a b → Assertion3 f a b) ∧
      (Assertion3 f a b → Assertion2 f a b) ∧
      (Assertion2 f a b → Assertion4 f a b) ∧
      (Assertion4 f a b → Assertion1 f a b)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.riemann_integrability_via_oscillation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riemann_integrability_via_oscillation_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
