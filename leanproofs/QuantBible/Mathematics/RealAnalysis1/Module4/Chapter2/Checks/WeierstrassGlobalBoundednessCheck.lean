import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.WeierstrassGlobalBoundedness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.WeierstrassGlobalBoundedness
# Markdown Proof: [[Proof of the Weierstrass Global Boundedness Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `IsCompact K` premise and exhibits `f(x) = 1 / x` on `K = Set.Ioo (0 : ℝ) 1`,
-- which is continuous on `K` yet admits no global bound `M > 0` on `K`.
/--
Demonstrates that removing compactness from `weierstrass_global_boundedness` invalidates the
conclusion: the reciprocal function `x ↦ 1 / x` is continuous on the non-compact open interval
`(0, 1)` yet is unbounded above in absolute value on `(0, 1)`.
-/
lemma weierstrass_global_boundedness_sensitivity_counterexample :
    ∃ (K : Set ℝ) (f : ℝ → ℝ),
      ContinuousOn f K ∧
      ¬ IsCompact K ∧
      ¬ (∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, |f x| ≤ M) := by
  have h_cont : ContinuousOn (fun x : ℝ => 1 / x) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const continuousOn_id ?_
    intro x hx
    exact ne_of_gt hx.1
  have h_unbounded :
      ¬ (∃ M : ℝ, 0 < M ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, |1 / x| ≤ M) := by
    rintro ⟨M, hM_pos, h_bound⟩
    let x : ℝ := 1 / (M + 1)
    have hM1_pos : 0 < M + 1 := by linarith
    have hx_pos : 0 < x := by positivity
    have hx_lt_one : x < 1 := by
      rw [show x = 1 / (M + 1) from rfl, div_lt_one hM1_pos]
      linarith
    have hx_mem : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx_pos, hx_lt_one⟩
    have h_val : |1 / x| = M + 1 := by
      have hx_ne : x ≠ 0 := ne_of_gt hx_pos
      have h_eq : 1 / x = M + 1 := by
        dsimp [x]
        field_simp
      rw [h_eq, abs_of_pos hM1_pos]
    have h_le : M + 1 ≤ M := by
      rw [← h_val]
      exact h_bound x hx_mem
    linarith
  have h_not_compact : ¬ IsCompact (Set.Ioo (0 : ℝ) 1) := by
    intro h_compact
    exact h_unbounded (weierstrass_global_boundedness (Set.Ioo (0 : ℝ) 1) (fun x => 1 / x)
      h_compact h_cont)
  exact ⟨Set.Ioo (0 : ℝ) 1, fun x => 1 / x, h_cont, h_not_compact, h_unbounded⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (K : Set ℝ)
    (f : ℝ → ℝ)
    (h_compact : IsCompact K)
    (h_cont : ContinuousOn f K) : True := by
  have _ : IsCompact K ∧ ContinuousOn f K := ⟨h_compact, h_cont⟩
  fail_if_success
    (have _ : ¬ (∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, |f x| ≤ M) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ M : ℝ, 0 < M ∧ ∀ x ∈ K, |f x| ≤ M) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.weierstrass_global_boundedness_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_global_boundedness_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
