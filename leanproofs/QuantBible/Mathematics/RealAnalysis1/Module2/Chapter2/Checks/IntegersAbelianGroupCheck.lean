import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IntegersAbelianGroup

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IntegersAbelianGroup
# Markdown Proof: [[Proof of When Integers are Abelian]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing `m ≠ 1` from `integers_nonzero_mul_inv_not_mem` admits
`m = 1 ∈ RealInt`, whose multiplicative inverse `1⁻¹ = 1` does belong to `RealInt`.
-/
lemma integers_mul_inv_at_one_counterexample :
    ∃ m : ℝ, m ∈ RealInt ∧ m ≠ 0 ∧ m ≠ -1 ∧ m⁻¹ ∈ RealInt := by
  refine ⟨1, Or.inr one_mem_realNat, by norm_num, by norm_num, ?_⟩
  rw [inv_one]
  exact Or.inr one_mem_realNat

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    {m : ℝ}
    (hm : m ∈ RealInt)
    (h_ne_zero : m ≠ 0)
    (h_ne_one : m ≠ 1)
    (h_ne_neg_one : m ≠ -1) : True := by
  have _ := hm
  have _ := h_ne_zero
  have _ := h_ne_one
  have _ := h_ne_neg_one
  fail_if_success (have _ : m⁻¹ ∈ RealInt := by aesop)
  fail_if_success (have _ : m⁻¹ ∈ RealInt := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.integers_mul_inv_at_one_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integers_mul_inv_at_one_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
