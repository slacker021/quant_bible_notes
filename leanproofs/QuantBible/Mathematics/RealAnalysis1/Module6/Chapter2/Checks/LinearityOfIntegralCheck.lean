import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.LinearityOfIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.LinearityOfIntegral
# Markdown Proof: [[Proof of the Linearity of the Riemann Integral]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `hf` (integrability of `f`) and exhibits `f(x) = x⁻¹`, `g(x) = 0` on `[0, 1]`
-- with `α = 1`, `β = 0`, where the remaining premises hold but `α * f + β * g` is not integrable.
/--
Demonstrates that removing the integrability hypothesis on `f` admits a concrete model
on `[0, 1]` with `g` integrable and `a < b` for which the linear combination fails to
be interval integrable.
-/
lemma linearity_of_integral_sensitivity_counterexample :
    ∃ (f g : ℝ → ℝ) (a b α β : ℝ),
      a < b ∧
      IntervalIntegrable g volume a b ∧
      ¬ IntervalIntegrable (fun x => α * f x + β * g x) volume a b := by
  refine ⟨fun x => x⁻¹, fun _ => 0, 0, 1, 1, 0, by norm_num, intervalIntegrable_const, ?_⟩
  have h_eq : (fun x : ℝ => (1 : ℝ) * x⁻¹ + (0 : ℝ) * 0) = fun x => x⁻¹ := by
    ext x
    ring
  rw [h_eq, intervalIntegrable_inv_iff]
  push Not
  refine ⟨by norm_num, ?_⟩
  exact ⟨by norm_num, by norm_num⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f g : ℝ → ℝ)
    (a b α β : ℝ)
    (h_order : a < b)
    (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) : True := by
  have _ := And.intro h_order (And.intro hf hg)
  fail_if_success
    (have _ :
        ¬ (IntervalIntegrable (fun x => α * f x + β * g x) volume a b ∧
           ∫ x in a..b, (α * f x + β * g x) =
             α * (∫ x in a..b, f x) + β * (∫ x in a..b, g x)) := by aesop)
  fail_if_success
    (have _ :
        ¬ (IntervalIntegrable (fun x => α * f x + β * g x) volume a b ∧
           ∫ x in a..b, (α * f x + β * g x) =
             α * (∫ x in a..b, f x) + β * (∫ x in a..b, g x)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks.linearity_of_integral_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearity_of_integral_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks
