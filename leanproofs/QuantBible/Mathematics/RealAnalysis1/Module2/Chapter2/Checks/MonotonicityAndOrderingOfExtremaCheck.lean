import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.MonotonicityAndOrderingOfExtrema

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.MonotonicityAndOrderingOfExtrema
# Markdown Proof: [[Proof of Monotonicity and Ordering of Extrema]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the exhaustion/closeness premise from
`sup_eq_inf_of_separated_and_tight` admits `X = {0}` and `Y = {1}`, which satisfy
all separation hypotheses yet have `sSup X = 0 ≠ 1 = sInf Y`.
-/
lemma sup_eq_inf_without_tightness_counterexample :
    ∃ (X Y : Set ℝ),
      X.Nonempty ∧
      Y.Nonempty ∧
      (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) ∧
      sSup X ≠ sInf Y := by
  refine ⟨{0}, {1}, ⟨0, rfl⟩, ⟨1, rfl⟩, ?_, ?_⟩
  · intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
    norm_num
  · rw [csSup_singleton, csInf_singleton]
    norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (X Y : Set ℝ)
    (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty)
    (h_sep : ∀ x ∈ X, ∀ y ∈ Y, x ≤ y)
    (h_tight : X ∪ Y = Set.univ ∨ ∀ ε : ℝ, 0 < ε → ∃ x ∈ X, ∃ y ∈ Y, y - x < ε) : True := by
  have _ := hX_ne
  have _ := hY_ne
  have _ := h_sep
  have _ := h_tight
  fail_if_success (have _ : ¬ (sSup X = sInf Y) := by aesop)
  fail_if_success (have _ : ¬ (sSup X = sInf Y) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.sup_eq_inf_without_tightness_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sup_eq_inf_without_tightness_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
