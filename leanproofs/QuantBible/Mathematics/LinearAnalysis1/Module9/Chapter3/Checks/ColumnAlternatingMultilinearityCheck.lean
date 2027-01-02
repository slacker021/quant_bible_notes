import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.ColumnAlternatingMultilinearity

/-!
# Audit File for: Module9.Chapter3.ColumnAlternatingMultilinearity
# Markdown Proof: [[Proof of Column-Alternating Multilinearity of the Matrix Determinant]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.Checks

open scoped Matrix

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping `i ≠ j` in `det_cols_eq_zero_of_eq` admits
-- the standard basis at `n = 2` over `ℚ` where `v 0 = v 0` yet `det ≠ 0`.
lemma det_cols_eq_zero_sensitivity_counterexample :
    ∃ (v : Fin 2 → Fin 2 → ℚ) (i j : Fin 2), v i = v j ∧ Matrix.det (Matrix.of v)ᵀ ≠ 0 := by
  refine ⟨fun k => Pi.single k (1 : ℚ), 0, 0, rfl, ?_⟩
  rw [← colDetAlt_apply, colDetAlt_std_basis]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [CommRing F] {n : ℕ}
    (v : Fin n → Fin n → F) : True := by
  have _ := v
  fail_if_success
    (have _ : colDetAlt v ≠ Matrix.det (Matrix.of v)ᵀ := by grind)
  trivial

-- Audit 3: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.Checks.det_cols_eq_zero_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_cols_eq_zero_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.Checks
