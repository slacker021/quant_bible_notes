import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.LocalNeighborhoodInvarianceOfSign
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.LocalNeighborhoodInvarianceOfSign
# Markdown Proof: [[Proof of Local Neighborhood Invariance of Sign]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `f a ≠ 0` and exhibits the continuous identity function `f x = x` on `Set.univ`
-- at `a = 0`, where `f 0 = 0` prevents any strictly positive local lower bound `c ≤ |f x|`.
/--
Demonstrates that removing the non-vanishing premise `f a ≠ 0` causes the conclusion of
`local_neighborhood_invariance_of_sign` to fail: the identity function on `Set.univ` is
ε-δ continuous at `0`, yet no positive `δ₀` and `c` can satisfy `c ≤ |f x|` for all
`x ∈ Set.univ` with `|x - 0| < δ₀` because `x = 0` yields `|f 0| = 0`.
-/
lemma local_neighborhood_invariance_of_sign_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      a ∈ E ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ∧
      ¬ (∃ δ₀ > 0, ∃ c > 0, ∀ x ∈ E, |x - a| < δ₀ →
        ((0 < f a → 0 < f x) ∧ (f a < 0 → f x < 0)) ∧ c ≤ |f x|) := by
  refine ⟨Set.univ, fun x => x, 0, Set.mem_univ 0, ?_, ?_⟩
  · intro ε hε
    exact ⟨ε, hε, fun x _ hx => hx⟩
  · rintro ⟨δ₀, hδ₀_pos, c, hc_pos, h_claim⟩
    have h_at_zero := h_claim 0 (Set.mem_univ 0) (by simpa using hδ₀_pos)
    have h_bound : c ≤ |(0 : ℝ)| := h_at_zero.2
    rw [abs_zero] at h_bound
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that `linarith` cannot derive `¬ Conclusion` from the
-- theorem's premises.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ E)
    (h_cont : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε)
    (h_ne : f a ≠ 0) : True := by
  have _ := ha
  have _ := h_cont
  have _ := h_ne
  fail_if_success
    (have _ :
      ¬ (∃ δ₀ > 0, ∃ c > 0, ∀ x ∈ E, |x - a| < δ₀ →
        ((0 < f a → 0 < f x) ∧ (f a < 0 → f x < 0)) ∧ c ≤ |f x|) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.local_neighborhood_invariance_of_sign_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_neighborhood_invariance_of_sign_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
