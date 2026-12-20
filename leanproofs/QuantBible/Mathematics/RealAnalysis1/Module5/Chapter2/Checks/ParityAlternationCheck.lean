import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.ParityAlternation

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.ParityAlternation
# Markdown Proof: [[Proof of Parity Alternation Under Differentiation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the connectedness premise `h_conn` in Corollary 3 and exhibits a locally
-- constant odd function on `E = {x : ℝ | x ≠ 0}` (not containing `0` and disconnected):
-- its derivative is identically `0` (hence odd), yet `f` is not even.
/--
Demonstrates that removing connectedness (and `0 ∈ E`) in Corollary 3 admits a
smooth function whose derivative is odd (`0` everywhere) on a symmetric open set,
yet `f` is not even.
-/
lemma deriv_odd_iff_even_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ),
      IsOpen E ∧
      (∀ x, x ∈ E ↔ -x ∈ E) ∧
      DifferentiableOn ℝ f E ∧
      (∀ x ∈ E, derivWithin f E (-x) = -derivWithin f E x) ∧
      ¬ (∀ x ∈ E, f (-x) = f x) := by
  let E : Set ℝ := {x : ℝ | x ≠ 0}
  let f : ℝ → ℝ := fun x => if 0 < x then 1 else -1
  have h_open : IsOpen E := isOpen_ne
  have h_symm : ∀ x, x ∈ E ↔ -x ∈ E := by
    intro x
    simp [E]
  have h_has_deriv : ∀ x ∈ E, HasDerivWithinAt f 0 E x := by
    intro x hx
    have h_pos_or_neg : 0 < x ∨ x < 0 := lt_or_gt_of_ne (Ne.symm hx)
    rcases h_pos_or_neg with hpos | hneg
    · have h_ev : f =ᶠ[nhds x] (fun _ => (1 : ℝ)) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Set.Ioi (0 : ℝ) from hpos)] with y hy
        dsimp only [f]
        exact ite_eq_left (by exact hy)
      exact (hasDerivAt_const x (1 : ℝ) |>.congr_of_eventuallyEq h_ev).hasDerivWithinAt
    · have h_ev : f =ᶠ[nhds x] (fun _ => (-1 : ℝ)) := by
        filter_upwards [isOpen_Iio.mem_nhds hneg] with y hy
        dsimp only [f]
        exact ite_eq_right (not_lt.mpr (le_of_lt hy))
      exact (hasDerivAt_const x (-1 : ℝ) |>.congr_of_eventuallyEq h_ev).hasDerivWithinAt
  have h_diff : DifferentiableOn ℝ f E := fun x hx => (h_has_deriv x hx).differentiableWithinAt
  refine ⟨E, f, h_open, h_symm, h_diff, ?_, ?_⟩
  · intro x hx
    have h1 : derivWithin f E x = 0 := (h_has_deriv x hx).derivWithin (h_open.uniqueDiffOn x hx)
    have h2 : derivWithin f E (-x) = 0 :=
      (h_has_deriv (-x) ((h_symm x).mp hx)).derivWithin
        (h_open.uniqueDiffOn (-x) ((h_symm x).mp hx))
    linarith
  · intro h_even
    have h1 : f (-1) = f 1 := h_even 1 (by simp [E])
    dsimp only [f] at h1
    norm_num at h1

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (h_symm : ∀ x, x ∈ E ↔ -x ∈ E)
    (h_uniq : UniqueDiffOn ℝ E)
    (h_diff : DifferentiableOn ℝ f E)
    (h_even : ∀ x ∈ E, f (-x) = f x) : True := by
  have _ : (∀ x, x ∈ E ↔ -x ∈ E) ∧ UniqueDiffOn ℝ E ∧ DifferentiableOn ℝ f E ∧
      (∀ x ∈ E, f (-x) = f x) := ⟨h_symm, h_uniq, h_diff, h_even⟩
  fail_if_success
    (have _ : ¬ (∀ x ∈ E, derivWithin f E (-x) = -derivWithin f E x) := by tauto)
  fail_if_success
    (have _ : ¬ (∀ x ∈ E, derivWithin f E (-x) = -derivWithin f E x) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.deriv_odd_iff_even_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv_odd_iff_even_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
