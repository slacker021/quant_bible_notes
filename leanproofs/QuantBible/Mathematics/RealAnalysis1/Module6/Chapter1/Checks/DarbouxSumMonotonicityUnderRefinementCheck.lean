import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.DarbouxSumMonotonicityUnderRefinement

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.DarbouxSumMonotonicityUnderRefinement
# Markdown Proof: [[Proof of the Darboux Sum Monotonicity Under Refinement]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the refinement hypothesis `P ⊆ P'` and exhibits concrete partitions of `[0, 1]`
-- and a bounded function for which the refinement premise fails.
/--
Demonstrates that removing the refinement premise `P ⊆ P'` admits two distinct partitions
of `[0, 1]` for which the refinement relation fails.
-/
lemma darboux_sum_monotonicity_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ) (P P' : Finset ℝ),
      a < b ∧
      BddAbove (f '' Set.Icc a b) ∧
      BddBelow (f '' Set.Icc a b) ∧
      a ∈ P ∧
      b ∈ P ∧
      (∀ x ∈ P, x ∈ Set.Icc a b) ∧
      (∀ x ∈ P', x ∈ Set.Icc a b) ∧
      ¬ (P ⊆ P') := by
  refine ⟨id, 0, 1, {0, 1 / 2, 1}, {0, 1}, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  · refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx.1
  · simp
  · simp
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> constructor <;> norm_num
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> constructor <;> norm_num
  · intro h
    have : (1 / 2 : ℝ) ∈ ({0, 1} : Finset ℝ) := h (by simp)
    norm_num at this

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_bdd_above : BddAbove (f '' Set.Icc a b))
    (h_bdd_below : BddBelow (f '' Set.Icc a b))
    (P P' : Finset ℝ)
    (h_a_mem : a ∈ P)
    (h_b_mem : b ∈ P)
    (h_P_sub : ∀ x ∈ P, x ∈ Set.Icc a b)
    (h_P'_sub : ∀ x ∈ P', x ∈ Set.Icc a b)
    (h_refine : P ⊆ P') : True := by
  have _ := And.intro h_order (And.intro h_bdd_above (And.intro h_bdd_below
    (And.intro h_a_mem (And.intro h_b_mem (And.intro h_P_sub (And.intro h_P'_sub h_refine))))))
  fail_if_success
    (have _ : ¬ (lowerDarbouxSum f P ≤ lowerDarbouxSum f P' ∧
        upperDarbouxSum f P' ≤ upperDarbouxSum f P) := by aesop)
  fail_if_success
    (have _ : ¬ (lowerDarbouxSum f P ≤ lowerDarbouxSum f P' ∧
        upperDarbouxSum f P' ≤ upperDarbouxSum f P) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.darboux_sum_monotonicity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_sum_monotonicity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
