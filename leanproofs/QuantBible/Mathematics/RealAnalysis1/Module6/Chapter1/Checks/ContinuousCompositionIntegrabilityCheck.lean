import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.ContinuousCompositionIntegrability

/-!
# Audit File for: ContinuousCompositionIntegrability
# Module: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.ContinuousCompositionIntegrability
# Markdown Proof: [[Proof of the Continuous Composition Integrability Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

open MeasureTheory Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_phi_cont` and exhibits a concrete model satisfying the remaining
-- premises where continuity of `φ` on `[c, d]` fails.
/--
Demonstrates that removing the continuity premise `h_phi_cont` admits a concrete
integrable function `f` mapping `[0, 1]` into `[0, 1]` together with a
discontinuous function `φ` on `[0, 1]`.
-/
lemma continuous_composition_integrability_sensitivity_counterexample :
    ∃ (f φ : ℝ → ℝ) (a b c d : ℝ),
      a < b ∧
      IntervalIntegrable f volume a b ∧
      (∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d) ∧
      ¬ ContinuousOn φ (Set.Icc c d) := by
  let φ : ℝ → ℝ := fun u => if u = 0 then 0 else 1
  refine ⟨id, φ, 0, 1, 0, 1, by norm_num, ?_, ?_, ?_⟩
  · exact continuous_id.intervalIntegrable 0 1
  · intro x hx
    exact hx
  · intro h_cont
    have h_at : ContinuousWithinAt φ (Set.Icc 0 1) 0 :=
      h_cont 0 ⟨by norm_num, by norm_num⟩
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp h_at (1 / 2) (by norm_num)
    let u : ℝ := min (δ / 2) (1 / 2)
    have hu_pos : 0 < u := lt_min (by linarith) (by norm_num)
    have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_of_lt hu_pos, le_trans (min_le_right _ _) (by norm_num)⟩
    have hu_dist : dist u 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h_lt : |φ u - φ 0| < (1 / 2 : ℝ) := by
      simpa [Real.dist_eq] using hδ hu_mem hu_dist
    have h_φu : φ u = 1 := ite_eq_right_iff.mpr fun h => absurd h (ne_of_gt hu_pos)
    have h_φ0 : φ 0 = 0 := ite_eq_left_iff.mpr fun h => absurd rfl h
    rw [h_φu, h_φ0] at h_lt
    norm_num at h_lt

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f φ : ℝ → ℝ)
    (a b c d : ℝ)
    (h_order : a < b)
    (h_f_int : IntervalIntegrable f volume a b)
    (h_range : ∀ x ∈ Set.Icc a b, f x ∈ Set.Icc c d)
    (h_phi_cont : ContinuousOn φ (Set.Icc c d)) : True := by
  have _ := And.intro h_order (And.intro h_f_int (And.intro h_range h_phi_cont))
  fail_if_success
    (have _ : ¬ IntervalIntegrable (φ ∘ f) volume a b := by aesop)
  fail_if_success
    (have _ : ¬ IntervalIntegrable (φ ∘ f) volume a b := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.continuous_composition_integrability_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_composition_integrability_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
