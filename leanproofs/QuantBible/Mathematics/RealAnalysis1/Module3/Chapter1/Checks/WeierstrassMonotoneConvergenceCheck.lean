import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.WeierstrassMonotoneConvergence

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.WeierstrassMonotoneConvergence
# Markdown Proof: [[Proof of Weierstrass Theorem on Monotonic Sequences]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the bounded-above premise from `weierstrass_monotone_nondecreasing`
admits the monotone sequence `x n = (n : ℝ)`, which diverges in `ℝ`.
-/
lemma weierstrass_unbounded_monotone_counterexample :
    ∃ x : ℕ → ℝ, Monotone x ∧ ¬ (∃ s : ℝ, Filter.Tendsto x Filter.atTop (nhds s)) := by
  refine ⟨fun n => (n : ℝ), ?_, ?_⟩
  · intro m n hmn
    exact Nat.cast_le.mpr hmn
  · rintro ⟨s, h_tendsto⟩
    rw [Metric.tendsto_atTop] at h_tendsto
    obtain ⟨N, hN⟩ := h_tendsto 1 (by norm_num)
    obtain ⟨M, hM⟩ := exists_nat_gt s
    let n := max N (M + 1)
    have h_dist : dist ((n : ℝ)) s < 1 := hN n (le_max_left _ _)
    rw [Real.dist_eq, abs_lt] at h_dist
    have h_n_gt : (M : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast le_max_right N (M + 1)
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (x : ℕ → ℝ)
    (h_mono : Monotone x)
    (h_bdd : BddAbove (Set.range x)) : True := by
  have _ := h_mono
  have _ := h_bdd
  fail_if_success (have _ : ¬ (∃ s : ℝ, Filter.Tendsto x Filter.atTop (nhds s)) := by aesop)
  fail_if_success (have _ : ¬ (∃ s : ℝ, Filter.Tendsto x Filter.atTop (nhds s)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.weierstrass_unbounded_monotone_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_unbounded_monotone_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
