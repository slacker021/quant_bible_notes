import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.VectorSpaceStructureQuotient

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.VectorSpaceStructureQuotient
# Markdown Proof: [[Proof of Vector Space Structure of the Quotient Space]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping the closure-under-addition requirement on a subset `S ⊆ ℝ`
-- allows `v₁ - v₂ ∈ S` and `w₁ - w₂ ∈ S` while `(v₁ + w₁) - (v₂ + w₂) ∉ S`.
/--
Certifies that the subspace closure hypothesis in `quotient_add_well_defined` is necessary:
the subset `S = {0, 1} ⊆ ℝ` contains `1 - 0` and `1 - 0`, yet fails to contain
`(1 + 1) - (0 + 0) = 2`.
-/
lemma quotient_add_sensitivity_counterexample :
    ∃ (S : Set ℝ) (v₁ v₂ w₁ w₂ : ℝ),
      (0 : ℝ) ∈ S ∧
      v₁ - v₂ ∈ S ∧
      w₁ - w₂ ∈ S ∧
      (v₁ + w₁) - (v₂ + w₂) ∉ S := by
  refine ⟨{ x : ℝ | x = 0 ∨ x = 1 }, 1, 0, 1, 0, ?_, ?_, ?_, ?_⟩
  · left; rfl
  · right; norm_num
  · right; norm_num
  · simp only [Set.mem_ofPred_eq]
    rintro (h | h) <;> norm_num at h

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U : Submodule F V) : True := by
  have _ := U
  fail_if_success
    (have _ : ¬ (∀ x y : V ⧸ U, x + y = y + x) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ x y : V ⧸ U, x + y = y + x) := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks.quotient_add_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_add_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks
