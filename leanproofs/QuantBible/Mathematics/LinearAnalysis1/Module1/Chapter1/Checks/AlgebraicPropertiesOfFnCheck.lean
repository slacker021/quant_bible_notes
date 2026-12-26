import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.AlgebraicPropertiesOfFn

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.AlgebraicPropertiesOfFn
# Markdown Proof: [[Proof of Algebraic Properties of Fn]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping the `x + w = 0` premise in `fn_neg_unique`
-- admits distinct vectors `x` and `w` at `n = 1` over `ℚ` with `w ≠ -x`.
/--
Demonstrates that removing the inverse hypothesis `x + w = 0` from
`fn_neg_unique` admits a concrete pair of vectors in `Fin 1 → ℚ` such that
`w ≠ -x`.
-/
lemma fn_neg_unique_sensitivity_counterexample :
    ∃ (x w : Fin 1 → ℚ), x + w ≠ 0 ∧ w ≠ -x := by
  refine ⟨fun _ => 0, fun _ => 1, ?_, ?_⟩
  · intro h_eq
    have h_coord : (0 : ℚ) + 1 = 0 := congr_fun h_eq ⟨0, Nat.zero_lt_one⟩
    rw [zero_add] at h_coord
    exact absurd h_coord (by decide)
  · intro h_eq
    have h_coord : (1 : ℚ) = -(0 : ℚ) := congr_fun h_eq ⟨0, Nat.zero_lt_one⟩
    rw [neg_zero] at h_coord
    exact absurd h_coord (by decide)

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F] {n : ℕ}
    (x y : Fin n → F) : True := by
  have _ := (x, y)
  fail_if_success
    (have _ : x + y ≠ y + x := by grind)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.Checks.fn_neg_unique_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fn_neg_unique_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter1.Checks
