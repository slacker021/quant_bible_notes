import Mathlib.Analysis.Calculus.Deriv.Add
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.TwoSidedDerivativeEquivalence

/-!
# Audit File for: TwoSidedDerivativeEquivalence
# Markdown Proof: [[Proof of the Two-Sided Derivative Equivalence]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing equality between the left- and right-hand derivatives
admits `f(x) = |x|` at `x₀ = 0 ∈ interior Set.univ`, where both one-sided derivatives
exist (`-1` and `1`) yet no bilateral derivative exists.
-/
lemma two_sided_derivative_equivalence_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ L_left L_right : ℝ),
      x₀ ∈ interior E ∧
      HasDerivWithinAt f L_left (E ∩ Set.Iio x₀) x₀ ∧
      HasDerivWithinAt f L_right (E ∩ Set.Ioi x₀) x₀ ∧
      L_left ≠ L_right ∧
      ¬ ∃ L : ℝ, HasDerivWithinAt f L E x₀ := by
  have h_left_abs : HasDerivWithinAt (fun x : ℝ => |x|) (-1) (Set.univ ∩ Set.Iio 0) 0 := by
    have h_neg : HasDerivWithinAt (fun x : ℝ => -x) (-1) (Set.univ ∩ Set.Iio 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).neg.hasDerivWithinAt
    exact h_neg.congr (fun x hx => abs_of_neg hx.2) (by simp)
  have h_right_abs : HasDerivWithinAt (fun x : ℝ => |x|) 1 (Set.univ ∩ Set.Ioi 0) 0 := by
    have h_pos : HasDerivWithinAt (fun x : ℝ => x) 1 (Set.univ ∩ Set.Ioi 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
    exact h_pos.congr (fun x hx => abs_of_pos hx.2) (by simp)
  refine ⟨Set.univ, fun x => |x|, 0, -1, 1, by simp, h_left_abs, h_right_abs, by norm_num, ?_⟩
  rintro ⟨L, hL⟩
  have h_u_left : UniqueDiffWithinAt ℝ (Set.univ ∩ Set.Iio (0 : ℝ)) 0 := by
    rw [Set.univ_inter]
    exact uniqueDiffWithinAt_Iio 0
  have h_u_right : UniqueDiffWithinAt ℝ (Set.univ ∩ Set.Ioi (0 : ℝ)) 0 := by
    rw [Set.univ_inter]
    exact uniqueDiffWithinAt_Ioi 0
  have h_l_eq : L = -1 := by
    have h1 := (hL.mono Set.inter_subset_left).derivWithin h_u_left
    have h2 := h_left_abs.derivWithin h_u_left
    exact h1.symm.trans h2
  have h_r_eq : L = 1 := by
    have h1 := (hL.mono Set.inter_subset_left).derivWithin h_u_right
    have h2 := h_right_abs.derivWithin h_u_right
    exact h1.symm.trans h2
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ L : ℝ)
    (h_int : x₀ ∈ interior E) : True := by
  have _ := (E, f, x₀, L)
  have _ := h_int
  fail_if_success
    (have _ : ¬ (HasDerivWithinAt f L E x₀ ↔
        HasDerivWithinAt f L (E ∩ Set.Iio x₀) x₀ ∧
        HasDerivWithinAt f L (E ∩ Set.Ioi x₀) x₀) := by aesop)
  fail_if_success
    (have _ : ¬ (HasDerivWithinAt f L E x₀ ↔
        HasDerivWithinAt f L (E ∩ Set.Iio x₀) x₀ ∧
        HasDerivWithinAt f L (E ∩ Set.Ioi x₀) x₀) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.two_sided_derivative_equivalence_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_sided_derivative_equivalence_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks
