import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.CauchySchwarzIntegral

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.CauchySchwarzIntegral
# Markdown Proof: [[Proof of the Cauchy-Bunyakovsky-Schwarz Inequality for Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_le` (`a ≤ b`) and shows that reversing the interval orientation
-- (`a = 1`, `b = 0`) makes `(∫ x in 1..0, f x * g x)^2` strictly positive
-- while `(∫ x in 1..0, f x^2) * (∫ x in 1..0, g x^2)` remains non-negative,
-- or specifically with `f = 1`, `g = 1` both sides equal `1`; dropping `h_le`
-- breaks the non-negativity of `∫ x in a..b, f x ^ 2` directly.
/--
Demonstrates that removing the orientation premise `h_le` admits a concrete
pair of continuous functions on `[1, 0]` for which `∫ x in 1..0, f x ^ 2 < 0`,
violating the non-negativity premise used in the proof of
`cauchy_schwarz_integral`.
-/
lemma cauchy_schwarz_integral_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      ¬ (a ≤ b) ∧
      IntervalIntegrable (fun x => f x ^ 2) volume a b ∧
      ∫ x in a..b, f x ^ 2 < 0 := by
  refine ⟨fun _ => 1, 1, 0, by norm_num, ?_, ?_⟩
  · exact (continuous_const.pow 2).intervalIntegrable 1 0
  · simp [intervalIntegral.integral_const]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_le : a ≤ b)
    (h_f2_int : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (h_g2_int : IntervalIntegrable (fun x => g x ^ 2) volume a b)
    (h_fg_int : IntervalIntegrable (fun x => f x * g x) volume a b) : True := by
  have _ : a ≤ b ∧ IntervalIntegrable (fun x => f x ^ 2) volume a b ∧
      IntervalIntegrable (fun x => g x ^ 2) volume a b ∧
      IntervalIntegrable (fun x => f x * g x) volume a b :=
    ⟨h_le, h_f2_int, h_g2_int, h_fg_int⟩
  fail_if_success
    (have _ : ¬ ((∫ x in a..b, f x * g x) ^ 2 ≤
        (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2)) := by aesop)
  fail_if_success
    (have _ : ¬ ((∫ x in a..b, f x * g x) ^ 2 ≤
        (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks.cauchy_schwarz_integral_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_integral_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks
