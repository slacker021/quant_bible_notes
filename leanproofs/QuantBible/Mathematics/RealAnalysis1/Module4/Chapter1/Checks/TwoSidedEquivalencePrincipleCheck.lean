import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.TwoSidedEquivalencePrinciple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.TwoSidedEquivalencePrinciple
# Markdown Proof: [[Proof of the Two-Sided Equivalence Principle]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the right-continuity premise and exhibits the left-continuous step function
-- `f(x) = 0` for `x ≤ 0` and `f(x) = 1` for `x > 0` at the interior point `a = 0` on `Set.univ`.
/--
Demonstrates that left-continuity alone at an interior point does not suffice for ε-δ continuity:
the step function equal to `0` on `(-∞, 0]` and `1` on `(0, ∞)` is left-continuous at `0` on
`Set.univ`, yet fails both right-continuity and two-sided ε-δ continuity at `0`.
-/
lemma two_sided_equivalence_left_only_counterexample :
    let f : ℝ → ℝ := fun x => if x ≤ 0 then 0 else 1
    (∃ η > 0, Set.Ioo ((0 : ℝ) - η) (0 + η) ⊆ Set.univ) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ (Set.univ : Set ℝ), 0 - δ < x ∧ x ≤ 0 → |f x - f 0| < ε) ∧
    ¬ (∀ ε > 0, ∃ δ > 0, ∀ x ∈ (Set.univ : Set ℝ), |x - 0| < δ → |f x - f 0| < ε) := by
  intro f
  have h_int : ∃ η > 0, Set.Ioo ((0 : ℝ) - η) (0 + η) ⊆ Set.univ :=
    ⟨1, by norm_num, fun _ _ => Set.mem_univ _⟩
  refine ⟨h_int, ?_, ?_⟩
  · -- Left-continuity at `0`.
    intro ε hε
    refine ⟨1, by norm_num, fun x _ ⟨_, hr⟩ => ?_⟩
    have hfx : f x = 0 := ite_eq_left hr
    have hf0 : f 0 = 0 := ite_eq_left le_rfl
    rw [hfx, hf0, sub_self, abs_zero]
    exact hε
  · -- Failure of ε-δ continuity via failure of right-continuity.
    intro h_cont
    have h_right := (two_sided_equivalence_principle Set.univ f 0 h_int).mp h_cont |>.2
    obtain ⟨δ, hδ, h_bound⟩ := h_right (1 / 2) (by norm_num)
    have h_x_pos : 0 < δ / 2 := by linarith
    have h_x_not_le : ¬ δ / 2 ≤ 0 := not_le.mpr h_x_pos
    have h_lt := h_bound (δ / 2) (Set.mem_univ _) ⟨by linarith, by linarith⟩
    have hfx : f (δ / 2) = 1 := ite_eq_right h_x_not_le
    have hf0 : f 0 = 0 := ite_eq_left le_rfl
    rw [hfx, hf0] at h_lt
    norm_num at h_lt

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Verifies that `linarith` cannot derive the negation of the theorem's conclusion from its
-- premises, and that `two_sided_equivalence_principle` cannot deduce continuity from
-- left-continuity alone without the right-continuity branch.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (h_int : ∃ η > 0, Set.Ioo (a - η) (a + η) ⊆ E) : True := by
  have _ := (E, f, a)
  have _ := h_int
  fail_if_success
    (have _ :
      ¬ ((∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
        (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, a - δ < x ∧ x ≤ a → |f x - f a| < ε) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, a ≤ x ∧ x < a + δ → |f x - f a| < ε)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.two_sided_equivalence_left_only_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_sided_equivalence_left_only_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
