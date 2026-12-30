import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.IntegrabilityWithFinitelyManyDiscontinuities

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1
  .IntegrabilityWithFinitelyManyDiscontinuities
# Markdown Proof: [[Proof of the Integrability of Functions with Finitely Many Discontinuities]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the boundedness premise `h_bdd` and exhibits a concrete function on [0, 1]
-- with finitely many discontinuities (only at 0) that fails to be interval integrable.
/--
Demonstrates that removing the boundedness premise admits a function on `[0, 1]`
with at most one discontinuity that fails to satisfy `IntervalIntegrable`.
-/
lemma integrability_with_finitely_many_discontinuities_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ({x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}).Finite ∧
      ¬ IntervalIntegrable f volume a b := by
  let f : ℝ → ℝ := fun x => x⁻¹
  refine ⟨f, 0, 1, by norm_num, ?_, ?_⟩
  · refine Set.Finite.subset (Set.finite_singleton (0 : ℝ)) ?_
    intro x hx
    by_contra h_ne
    have hx_ne : x ≠ 0 := by
      simpa [Set.mem_singleton_iff] using h_ne
    exact hx.2 ((continuousAt_inv₀ hx_ne).continuousWithinAt)
  · intro h_int
    have h_not : ¬ IntervalIntegrable (fun x : ℝ => x⁻¹) volume (0 : ℝ) 1 := by
      rw [intervalIntegrable_inv_iff]
      simp
    exact h_not h_int

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b M : ℝ)
    (h_order : a < b)
    (h_M_pos : 0 < M)
    (h_bdd : ∀ x ∈ Icc a b, |f x| ≤ M)
    (h_disc_fin : ({x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}).Finite) : True := by
  have _ : a < b ∧ 0 < M ∧
      (∀ x ∈ Icc a b, |f x| ≤ M) ∧
      ({x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}).Finite :=
    ⟨h_order, h_M_pos, h_bdd, h_disc_fin⟩
  fail_if_success
    (have _ : ¬ IntervalIntegrable f volume a b := by aesop)
  fail_if_success
    (have _ : ¬ IntervalIntegrable f volume a b := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.integrability_with_finitely_many_discontinuities_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrability_with_finitely_many_discontinuities_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
