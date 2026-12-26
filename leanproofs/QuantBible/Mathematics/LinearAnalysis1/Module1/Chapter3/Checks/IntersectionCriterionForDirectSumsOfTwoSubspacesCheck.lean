import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.IntersectionCriterionForDirectSumsOfTwoSubspaces

/-!
# Audit File for: IntersectionCriterionForDirectSumsOfTwoSubspaces
# Markdown Proof: [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that without the trivial-intersection hypothesis (`U ⊓ W = ⊥`),
two non-trivial subspaces of `ℝ` admit a non-zero representation of `0`,
violating the zero-representation criterion for direct sums.
-/
lemma intersection_criterion_sensitivity_counterexample :
    ∃ (U W : Submodule ℝ ℝ),
      U ⊓ W ≠ ⊥ ∧
      ¬ (∀ u ∈ U, ∀ w ∈ W, u + w = 0 → u = 0 ∧ w = 0) := by
  refine ⟨⊤, ⊤, ?_, ?_⟩
  · intro h
    have hmem : (1 : ℝ) ∈ (⊤ : Submodule ℝ ℝ) ⊓ ⊤ := ⟨trivial, trivial⟩
    rw [h] at hmem
    have h1 : (1 : ℝ) = 0 := (Submodule.mem_bot ℝ).mp hmem
    norm_num at h1
  · intro h
    have hpair : (1 : ℝ) = 0 ∧ (-1 : ℝ) = 0 := h 1 trivial (-1) trivial (by norm_num)
    norm_num at hpair

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V)
    (h_inter : U ⊓ W = ⊥) : True := by
  have _ := h_inter
  fail_if_success
    (have _ : ¬ (∀ u ∈ U, ∀ w ∈ W, u + w = 0 → u = 0 ∧ w = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ u ∈ U, ∀ w ∈ W, u + w = 0 → u = 0 ∧ w = 0) := by trivial)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.Checks.intersection_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms intersection_criterion_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module1.Chapter3.Checks
