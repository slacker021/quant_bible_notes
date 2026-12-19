import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.UncountabilityOfIrrationalNumbers

/-!
# Audit File for: Module2.Chapter4.UncountabilityOfIrrationalNumbers
# Markdown Proof: [[Proof of the Uncountability of the Irrational Numbers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that replacing the uncountable ambient space `ℝ` with the countable
-- space `ℚ` invalidates the conclusion that the complement of `ℚ` is uncountable,
-- and shows that the strict positivity index shift `(n + 1)` is required because
-- `0 * √2 = 0` is rational rather than irrational.
/--
Demonstrates that omitting the shift `n ↦ n + 1` in `s_n = n * √2` fails at `n = 0`
because `0 * √2 = 0` is rational.
-/
lemma zero_multiple_sqrt_two_not_irrational :
    ¬ Irrational ((0 : ℝ) * Real.sqrt 2) := by
  intro h_irr
  have h_zero : (0 : ℝ) * Real.sqrt 2 = ((0 : ℚ) : ℝ) := by norm_num
  exact h_irr ⟨0, h_zero.symm⟩

/--
Demonstrates that the complement of a countable subset inside a countable ambient
type need not be uncountable: in `ℚ`, `Set.range (id : ℚ → ℚ)` is countable and
its complement is also countable (in fact empty).
-/
lemma countable_ambient_complement_countable :
    ((Set.range (id : ℚ → ℚ))ᶜ).Countable := by
  have h_empty : (Set.range (id : ℚ → ℚ))ᶜ = ∅ := by
    ext x
    simp
  rw [h_empty]
  exact Set.countable_empty

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example : True := by
  fail_if_success
    (have _ : ((Set.range ((↑) : ℚ → ℝ))ᶜ).Countable := by aesop)
  fail_if_success
    (have _ : ((Set.range ((↑) : ℚ → ℝ))ᶜ).Countable := by linarith)
  fail_if_success
    (have _ : Cardinal.mk { x : ℝ // Irrational x } ≠ Cardinal.continuum := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.zero_multiple_sqrt_two_not_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zero_multiple_sqrt_two_not_irrational

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.countable_ambient_complement_countable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms countable_ambient_complement_countable

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks
