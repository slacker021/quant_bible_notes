import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.NewtonLeibnizFormula

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.NewtonLeibnizFormula
# Markdown Proof: [[Proof of the Newton-Leibniz Formula]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks

open MeasureTheory

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the continuity hypothesis `h_cont` on `[a, b]` and exhibits a concrete
-- primitive with a jump discontinuity at the right endpoint `b = 1`.
/--
Demonstrates that removing the continuity premise on the closed interval `[a, b]`
admits a concrete model satisfying `a < b`, integrability of `f`, and
differentiability `Φ' = f` on the open interval `(a, b)`, yet violating
`∫ x in a..b, f x = Φ b - Φ a`.
-/
lemma newton_leibniz_sensitivity_counterexample :
    ∃ (a b : ℝ) (f Φ : ℝ → ℝ),
      a < b ∧
      IntervalIntegrable f volume a b ∧
      (∀ x ∈ Set.Ioo a b, HasDerivAt Φ (f x) x) ∧
      ¬ (∫ x in a..b, f x = Φ b - Φ a) := by
  let Φ : ℝ → ℝ := fun x => if x = 1 then 1 else 0
  refine ⟨0, 1, fun _ => 0, Φ, by norm_num, intervalIntegrable_const, ?_, ?_⟩
  · intro x hx
    have h_event : Φ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      simp [Φ, ne_of_lt hy.2]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_event
  · simp [Φ]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (a b : ℝ)
    (f Φ : ℝ → ℝ)
    (h_order : a < b)
    (h_int : IntervalIntegrable f volume a b)
    (h_cont : ContinuousOn Φ (Set.Icc a b))
    (h_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt Φ (f x) x) : True := by
  have _ := h_order
  have _ := h_int
  have _ := h_cont
  have _ := h_deriv
  fail_if_success
    (have _ : ¬ (∫ x in a..b, f x = Φ b - Φ a) := by aesop)
  fail_if_success
    (have _ : ¬ (∫ x in a..b, f x = Φ b - Φ a) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks.newton_leibniz_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms newton_leibniz_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks
