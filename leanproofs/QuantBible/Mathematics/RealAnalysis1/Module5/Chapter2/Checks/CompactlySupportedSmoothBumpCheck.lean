import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.CompactlySupportedSmoothBump

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.CompactlySupportedSmoothBump
# Markdown Proof: [[Proof of Existence of Compactly Supported Smooth Bump Functions]]
# Purpose: Kernel-checked non-constancy witness and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Non-Constancy Witness
-- Confirms `smoothBump` is not identically zero and vanishes outside `[-1, 1]`.
lemma smoothBump_nontrivial_counterexample :
    smoothBump 0 ≠ smoothBump 2 ∧
    (∀ x : ℝ, 1 ≤ |x| → smoothBump x = 0) := by
  refine ⟨?_, ?_⟩
  · have h0 : 0 < smoothBump 0 := by simp [smoothBump, Real.exp_pos]
    have h2 : smoothBump 2 = 0 := by simp [smoothBump]
    linarith
  · intro x hx
    simp [smoothBump, not_lt.mpr hx]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example : True := by
  fail_if_success (have _ : ¬ ContDiff ℝ (⊤ : ℕ∞) smoothBump := by tauto)
  fail_if_success (have _ : tsupport smoothBump ≠ Set.Icc (-1) 1 := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Audit Lemma
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.smoothBump_nontrivial_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothBump_nontrivial_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
