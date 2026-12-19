import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ContinuityOfCompositeFunctions
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ContinuityOfCompositeFunctions
# Markdown Proof: [[Proof of Continuity of Composite Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the continuity premise on the outer function `g` at `f a` and exhibits the continuous
-- identity map `f = id` composed with a step function `g` discontinuous at `0`.
/--
Demonstrates that removing the continuity hypothesis on the outer function `g` at `f a` allows
a composition `g ∘ f` to fail `ε`-`δ` continuity at `a` even when `f` is continuous and maps
`X` into `Y`.
-/
lemma continuity_of_composite_functions_sensitivity_counterexample :
    ∃ (X Y : Set ℝ) (f g : ℝ → ℝ) (a : ℝ),
      a ∈ X ∧
      (∀ x ∈ X, f x ∈ Y) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ X, |x - a| < δ → |f x - f a| < ε) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
        ∀ y ∈ Y, |y - f a| < η → |g y - g (f a)| < ε) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ X, |x - a| < δ → |(g ∘ f) x - (g ∘ f) a| < ε) := by
  let g : ℝ → ℝ := fun y => if y = 0 then 0 else 1
  have h_not_cont :
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ (Set.univ : Set ℝ), |x - 0| < δ → |g x - g 0| < ε) := by
    intro h_cont
    obtain ⟨δ, hδ_pos, hδ_bound⟩ := h_cont (1 / 2) (by norm_num)
    have h_ne : δ / 2 ≠ 0 := by linarith
    have h_dist : |δ / 2 - 0| < δ := by
      rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    have h_out : |g (δ / 2) - g 0| < 1 / 2 := hδ_bound (δ / 2) (Set.mem_univ _) h_dist
    have h_eval : |g (δ / 2) - g 0| = 1 := by
      simp [g, h_ne]
    linarith
  refine ⟨Set.univ, Set.univ, id, g, 0,
    Set.mem_univ 0, fun _ _ => Set.mem_univ _, ?_, ?_, ?_⟩
  · intro ε hε_pos
    exact ⟨ε, hε_pos, fun _ _ h_dist => h_dist⟩
  · exact h_not_cont
  · exact h_not_cont

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (X Y : Set ℝ)
    (f g : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ X)
    (hf_maps : ∀ x ∈ X, f x ∈ Y)
    (hf_cont : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ X, |x - a| < δ → |f x - f a| < ε)
    (hg_cont : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ Y, |y - f a| < η → |g y - g (f a)| < ε) : True := by
  have _ := ha
  have _ := hf_maps
  have _ := hf_cont
  have _ := hg_cont
  fail_if_success
    (have _ :
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ X, |x - a| < δ → |(g ∘ f) x - (g ∘ f) a| < ε) := by
      aesop)
  fail_if_success
    (have _ :
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ X, |x - a| < δ → |(g ∘ f) x - (g ∘ f) a| < ε) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.continuity_of_composite_functions_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuity_of_composite_functions_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
