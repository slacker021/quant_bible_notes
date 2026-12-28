import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.UnitEigenvalueRowColumnUnitSum

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.UnitEigenvalue
# Markdown Proof: [[Proof of Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators]]
# Purpose: Hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

open scoped BigOperators

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the row/column unit-sum premise admits a concrete
`2 × 2` real matrix (the zero matrix) for which `1` is not an eigenvalue.
-/
lemma unit_eigenvalue_sensitivity_counterexample :
    ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      1 ≤ n ∧
      ¬ (∃ v : Fin n → ℝ, v ≠ 0 ∧ Matrix.mulVecLin A v = (1 : ℝ) • v) := by
  refine ⟨2, (0 : Matrix (Fin 2) (Fin 2) ℝ), by decide, ?_⟩
  rintro ⟨v, hv_ne, hv_eig⟩
  have h_zero : (0 : Fin 2 → ℝ) = v := by
    simpa [Matrix.mulVecLin_apply] using hv_eig
  exact hv_ne h_zero.symm

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    (n : ℕ)
    (h_pos : 1 ≤ n)
    (A : Matrix (Fin n) (Fin n) 𝔽)
    (h_row : ∀ j : Fin n, ∑ k : Fin n, A j k = 1) : True := by
  have _ := A
  have _ := h_pos
  have _ := h_row
  fail_if_success
    (have _ : ¬ (∃ v : Fin n → 𝔽, v ≠ 0 ∧ Matrix.mulVecLin A v = (1 : 𝔽) • v) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ v : Fin n → 𝔽, v ≠ 0 ∧ Matrix.mulVecLin A v = (1 : 𝔽) • v) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.unit_eigenvalue_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unit_eigenvalue_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
