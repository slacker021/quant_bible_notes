import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.WeierstrassExtremeValueTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.WeierstrassExtremeValueTheorem
# Markdown Proof: [[Proof of the Weierstrass Extreme Value Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `IsCompact K` premise and exhibits `f = id` on `K = Set.Ioo (0 : ℝ) 1`,
-- which is non-empty and continuous on `K` yet attains neither a minimum nor a maximum on `K`.
/--
Demonstrates that removing compactness from `weierstrass_extreme_value_theorem` invalidates the
conclusion: the identity function `id` is continuous on the non-empty, non-compact open interval
`(0, 1)` yet attains no global minimum or maximum on `(0, 1)`.
-/
lemma weierstrass_extreme_value_theorem_sensitivity_counterexample :
    ∃ (K : Set ℝ) (f : ℝ → ℝ),
      K.Nonempty ∧
      ContinuousOn f K ∧
      ¬ IsCompact K ∧
      ¬ (∃ x_min ∈ K, ∃ x_max ∈ K,
          (∀ x ∈ K, f x_min ≤ f x) ∧
          (∀ x ∈ K, f x ≤ f x_max) ∧
          f x_min = sInf (f '' K) ∧
          f x_max = sSup (f '' K)) := by
  have h_nonempty : (Set.Ioo (0 : ℝ) 1).Nonempty := ⟨1 / 2, by norm_num, by norm_num⟩
  have h_cont : ContinuousOn (id : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) := continuousOn_id
  have h_no_extrema :
      ¬ (∃ x_min ∈ Set.Ioo (0 : ℝ) 1, ∃ x_max ∈ Set.Ioo (0 : ℝ) 1,
          (∀ x ∈ Set.Ioo (0 : ℝ) 1, id x_min ≤ id x) ∧
          (∀ x ∈ Set.Ioo (0 : ℝ) 1, id x ≤ id x_max) ∧
          id x_min = sInf (id '' Set.Ioo (0 : ℝ) 1) ∧
          id x_max = sSup (id '' Set.Ioo (0 : ℝ) 1)) := by
    rintro ⟨x_min, hx_min, _, _, h_min_le, _, _, _⟩
    have h_mid_mem : x_min / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx_min.1], by linarith [hx_min.2]⟩
    have h_le : x_min ≤ x_min / 2 := h_min_le (x_min / 2) h_mid_mem
    linarith [hx_min.1]
  have h_not_compact : ¬ IsCompact (Set.Ioo (0 : ℝ) 1) := by
    intro h_compact
    exact h_no_extrema (weierstrass_extreme_value_theorem (Set.Ioo (0 : ℝ) 1) id
      h_compact h_nonempty h_cont)
  exact ⟨Set.Ioo (0 : ℝ) 1, id, h_nonempty, h_cont, h_not_compact, h_no_extrema⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (K : Set ℝ)
    (f : ℝ → ℝ)
    (h_compact : IsCompact K)
    (h_nonempty : K.Nonempty)
    (h_cont : ContinuousOn f K) : True := by
  have _ : IsCompact K ∧ K.Nonempty ∧ ContinuousOn f K := ⟨h_compact, h_nonempty, h_cont⟩
  fail_if_success
    (have _ :
        ¬ (∃ x_min ∈ K, ∃ x_max ∈ K,
          (∀ x ∈ K, f x_min ≤ f x) ∧
          (∀ x ∈ K, f x ≤ f x_max) ∧
          f x_min = sInf (f '' K) ∧
          f x_max = sSup (f '' K)) := by aesop)
  fail_if_success
    (have _ :
        ¬ (∃ x_min ∈ K, ∃ x_max ∈ K,
          (∀ x ∈ K, f x_min ≤ f x) ∧
          (∀ x ∈ K, f x ≤ f x_max) ∧
          f x_min = sInf (f '' K) ∧
          f x_max = sSup (f '' K)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.weierstrass_extreme_value_theorem_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weierstrass_extreme_value_theorem_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
