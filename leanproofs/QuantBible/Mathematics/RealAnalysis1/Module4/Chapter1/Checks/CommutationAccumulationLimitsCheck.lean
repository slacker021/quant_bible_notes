import Aesop
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.CommutationAccumulationLimits

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.CommutationAccumulationLimits
# Markdown Proof: [[Proof of the Commutation of Continuous Mappings with Accumulation Limits]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (dropping continuity yields
  a function whose punctured limit exists yet differs from `f a`) and automated-solver
  smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample (Dropping Continuity)

/--
Demonstrates that removing the continuity premise allows a removable discontinuity
`f(x) = if x = 0 then 1 else 0` on `ℝ` at the accumulation point `a = 0`: the punctured
`ε`-`δ` limit exists and equals `0`, while `f 0 = 1`, so the limit does not equal `f a`.
-/
lemma removable_discontinuity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      a ∈ E ∧
      (∀ δ > 0, ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ) ∧
      (∃ L : ℝ, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L| < ε) ∧
      ¬ (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - f a| < ε) := by
  let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  refine ⟨Set.univ, f, 0, Set.mem_univ 0, ?_, ?_, ?_⟩
  · -- `0` is an accumulation point of `ℝ`.
    intro δ hδ_pos
    refine ⟨δ / 2, Set.mem_univ _, ?_, ?_⟩
    · rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    · rw [sub_zero, abs_of_pos (by linarith)]
      linarith
  · -- The punctured limit of `f` at `0` exists and equals `0`.
    refine ⟨0, ?_⟩
    intro ε hε_pos
    refine ⟨1, by norm_num, ?_⟩
    intro x _ hx_pos _
    have hx_ne : x ≠ 0 := sub_ne_zero.mp (abs_pos.mp hx_pos)
    dsimp [f]
    rw [ite_eq_right (by intro h; exact hx_ne h), sub_self, abs_zero]
    exact hε_pos
  · -- The punctured limit cannot equal `f 0 = 1`.
    intro h_lim
    rcases h_lim (1 / 2) (by norm_num) with ⟨δ, hδ_pos, hδ⟩
    have hx_pos : 0 < |δ / 2 - 0| := by
      rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    have hx_lt : |δ / 2 - 0| < δ := by
      rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    have hx_ne : δ / 2 ≠ 0 := by linarith
    have h_bound : |f (δ / 2) - f 0| < 1 / 2 := hδ (δ / 2) (Set.mem_univ _) hx_pos hx_lt
    dsimp [f] at h_bound
    rw [ite_eq_right (by intro h; exact hx_ne h), ite_eq_left rfl] at h_bound
    norm_num at h_bound

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (h_mem : a ∈ E)
    (h_acc : ∀ δ > 0, ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ) : True := by
  have _ := f
  have _ := And.intro h_mem h_acc
  fail_if_success
    (have _ : ¬ ((∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
      (∃ L : ℝ,
        (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L| < ε) ∧
        L = f a)) := by aesop)
  fail_if_success
    (have _ : ¬ ((∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
      (∃ L : ℝ,
        (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L| < ε) ∧
        L = f a)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.removable_discontinuity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms removable_discontinuity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
