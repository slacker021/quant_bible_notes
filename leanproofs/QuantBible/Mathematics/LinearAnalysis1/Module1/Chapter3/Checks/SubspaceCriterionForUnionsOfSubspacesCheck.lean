import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.SubspaceCriterionForUnionsOfSubspaces
import Mathlib.Algebra.Module.Prod
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Audit File for:
# QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.SubspaceCriterionForUnionsOfSubspaces
# Markdown Proof: [[Proof of Subspace Criterion for Unions of Subspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the containment hypothesis from Proposition 1 admits
two concrete subspaces of `ℝ × ℝ` (the coordinate axes) whose union is not a
subspace of `ℝ × ℝ`.
-/
lemma union_two_subspaces_sensitivity_counterexample :
    ∃ (U₁ U₂ : Submodule ℝ (ℝ × ℝ)),
      ¬ (U₁ ≤ U₂ ∨ U₂ ≤ U₁) ∧
      ¬ (∃ U : Submodule ℝ (ℝ × ℝ), (U : Set (ℝ × ℝ)) = (U₁ : Set (ℝ × ℝ)) ∪ (U₂ : Set (ℝ × ℝ))) := by
  let U₁ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {(1, 0)}
  let U₂ : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {(0, 1)}
  have h_not_12 : ¬ (U₁ ≤ U₂) := by
    intro h
    have h_mem : ((1 : ℝ), (0 : ℝ)) ∈ U₂ := h (Submodule.subset_span (Set.mem_singleton _))
    rcases Submodule.mem_span_singleton.mp h_mem with ⟨c, hc⟩
    have h1 : (0 : ℝ) = 1 := by
      simpa using congrArg Prod.fst hc
    norm_num at h1
  have h_not_21 : ¬ (U₂ ≤ U₁) := by
    intro h
    have h_mem : ((0 : ℝ), (1 : ℝ)) ∈ U₁ := h (Submodule.subset_span (Set.mem_singleton _))
    rcases Submodule.mem_span_singleton.mp h_mem with ⟨c, hc⟩
    have h1 : (0 : ℝ) = 1 := by
      simpa using congrArg Prod.snd hc
    norm_num at h1
  have h_not_sub : ¬ (U₁ ≤ U₂ ∨ U₂ ≤ U₁) := not_or.mpr ⟨h_not_12, h_not_21⟩
  refine ⟨U₁, U₂, h_not_sub, ?_⟩
  intro h_union
  exact h_not_sub ((union_two_subspaces_iff U₁ U₂).mp h_union)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽] {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (h_char : (1 : 𝔽) + 1 ≠ 0)
    (U₁ U₂ U₃ : Submodule 𝔽 V) : True := by
  have _ := h_char
  have _ := (U₁, U₂, U₃)
  fail_if_success
    (have _ :
        ¬ ((∃ U : Submodule 𝔽 V, (U : Set V) = (U₁ : Set V) ∪ (U₂ : Set V)) ↔
          U₁ ≤ U₂ ∨ U₂ ≤ U₁) := by aesop)
  fail_if_success
    (have _ :
        ¬ ((∃ U : Submodule 𝔽 V, (U : Set V) = (U₁ : Set V) ∪ (U₂ : Set V) ∪ (U₃ : Set V)) ↔
          (U₂ ≤ U₁ ∧ U₃ ≤ U₁) ∨ (U₁ ≤ U₂ ∧ U₃ ≤ U₂) ∨ (U₁ ≤ U₃ ∧ U₂ ≤ U₃)) := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks.union_two_subspaces_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms union_two_subspaces_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks
