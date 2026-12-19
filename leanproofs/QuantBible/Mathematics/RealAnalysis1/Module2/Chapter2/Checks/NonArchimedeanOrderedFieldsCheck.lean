import Aesop
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.NonArchimedeanOrderedFields

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.NonArchimedeanOrderedFields
# Markdown Proof: [[Proof of Non-Archimedean Ordering Fields]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that without adjoining a transcendental indeterminate `X`, the base
ordered field `ℚ` admits no element exceeding every natural number `k`.
-/
lemma rat_archimedean_contrast_counterexample :
    ¬ ∃ x : ℚ, ∀ k : ℕ, (k : ℚ) < x := by
  rintro ⟨x, hx⟩
  obtain ⟨k, hk⟩ := exists_nat_gt x
  exact not_lt_of_gt hk (hx k)

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (r₁ r₂ : FractionRing (Polynomial ℚ))
    (h₁ : ratFuncPos r₁)
    (h₂ : ratFuncPos r₂) : True := by
  have _ := h₁
  have _ := h₂
  fail_if_success (have _ : ¬ ratFuncPos (r₁ + r₂) := by aesop)
  fail_if_success (have _ : ¬ ratFuncPos (r₁ + r₂) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.rat_archimedean_contrast_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_archimedean_contrast_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
