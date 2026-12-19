import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IntegerClosure

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IntegerClosure
# Markdown Proof: [[Proof that Integer Operations Yield Integers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing `n ∈ RealInt` from `realInt_add_mem` admits `m = 1 ∈ RealInt`
and `n = 1 / 2 ∉ RealInt`, whose sum `3 / 2` does not belong to `RealInt`.
-/
lemma realInt_add_non_integer_counterexample :
    ∃ m n : ℝ, m ∈ RealInt ∧ m + n ∉ RealInt := by
  refine ⟨1, 1 / 2, Or.inr one_mem_realNat, ?_⟩
  intro h_mem
  rw [realInt_eq_intCast] at h_mem
  rcases h_mem with ⟨z, hz⟩
  have h1 : (1 : ℝ) < (z : ℝ) := by linarith
  have h2 : (z : ℝ) < (2 : ℝ) := by linarith
  have hz1 : (1 : ℤ) < z := by exact_mod_cast h1
  have hz2 : z < (2 : ℤ) := by exact_mod_cast h2
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test

example {m n : ℝ} (hm : m ∈ RealInt) (hn : n ∈ RealInt) : True := by
  have _ := hm
  have _ := hn
  fail_if_success (have _ : m + n ∉ RealInt := by aesop)
  fail_if_success (have _ : m * n ∉ RealInt := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.realInt_add_non_integer_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realInt_add_non_integer_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
