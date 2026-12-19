import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.IntersectionOfNestedClosedIntervals

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.IntersectionOfNestedClosedIntervals
# Markdown Proof: [[Proof of the Intersection of Nested Closed Intervals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the nestedness premise `h_nested` admits the disjoint
system `{[0, 1], [2, 3]}`, for which `sup A = 2 > 1 = inf B` and the intersection is empty.
-/
lemma intersection_of_nested_closed_intervals_unnested_counterexample :
    ∃ I : Set (Set ℝ),
      I.Nonempty ∧
      (∀ J ∈ I, ∃ a b : ℝ, a ≤ b ∧ J = Set.Icc a b) ∧
      ¬ (∃ α β : ℝ,
        IsLUB {a : ℝ | ∃ b : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} α ∧
        IsGLB {b : ℝ | ∃ a : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} β ∧
        α ≤ β ∧
        Set.Icc α β = ⋂ J ∈ I, J) := by
  let J₁ : Set ℝ := Set.Icc (0 : ℝ) 1
  let J₂ : Set ℝ := Set.Icc (2 : ℝ) 3
  let I : Set (Set ℝ) := {J₁, J₂}
  refine ⟨I, ⟨J₁, Or.inl rfl⟩, ?_, ?_⟩
  · intro J hJ
    rcases hJ with rfl | rfl
    · exact ⟨0, 1, by norm_num, rfl⟩
    · exact ⟨2, 3, by norm_num, rfl⟩
  · rintro ⟨α, β, hα_lub, hβ_glb, h_le, _⟩
    have h2_mem : (2 : ℝ) ∈ {a : ℝ | ∃ b : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} :=
      ⟨3, by norm_num, Or.inr rfl⟩
    have h1_mem : (1 : ℝ) ∈ {b : ℝ | ∃ a : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} :=
      ⟨0, by norm_num, Or.inl rfl⟩
    have h2_le_α : (2 : ℝ) ≤ α := hα_lub.1 h2_mem
    have hβ_le_1 : β ≤ (1 : ℝ) := hβ_glb.1 h1_mem
    linarith

/--
Demonstrates that removing the non-emptiness premise `h_nonempty` admits the empty
system `∅`, for which the endpoint sets are empty and no `[α, β]` equals `⋂ J ∈ ∅, J = Set.univ`.
-/
lemma intersection_of_nested_closed_intervals_empty_counterexample :
    ∃ I : Set (Set ℝ),
      (∀ J ∈ I, ∃ a b : ℝ, a ≤ b ∧ J = Set.Icc a b) ∧
      (∀ J₁ ∈ I, ∀ J₂ ∈ I, J₁ ⊆ J₂ ∨ J₂ ⊆ J₁) ∧
      ¬ (∃ α β : ℝ,
        IsLUB {a : ℝ | ∃ b : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} α ∧
        IsGLB {b : ℝ | ∃ a : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} β ∧
        α ≤ β ∧
        Set.Icc α β = ⋂ J ∈ I, J) := by
  refine ⟨∅, ?_, ?_, ?_⟩
  · intro _ hJ
    exact False.elim hJ
  · intro _ hJ₁
    exact False.elim hJ₁
  · rintro ⟨α, β, _, _, _, h_eq⟩
    have h_mem : β + 1 ∈ (⋂ J ∈ (∅ : Set (Set ℝ)), J) := by
      rw [Set.mem_iInter₂]
      intro _ hJ
      exact False.elim hJ
    rw [← h_eq] at h_mem
    linarith [h_mem.2]

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (I : Set (Set ℝ))
    (h_nonempty : I.Nonempty)
    (h_intervals : ∀ J ∈ I, ∃ a b : ℝ, a ≤ b ∧ J = Set.Icc a b)
    (h_nested : ∀ J₁ ∈ I, ∀ J₂ ∈ I, J₁ ⊆ J₂ ∨ J₂ ⊆ J₁) : True := by
  have _ := h_nonempty
  have _ := h_intervals
  have _ := h_nested
  fail_if_success
    (have _ : ¬ (∃ α β : ℝ,
      IsLUB {a : ℝ | ∃ b : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} α ∧
      IsGLB {b : ℝ | ∃ a : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} β ∧
      α ≤ β ∧
      Set.Icc α β = ⋂ J ∈ I, J) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ α β : ℝ,
      IsLUB {a : ℝ | ∃ b : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} α ∧
      IsGLB {b : ℝ | ∃ a : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} β ∧
      α ≤ β ∧
      Set.Icc α β = ⋂ J ∈ I, J) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.intersection_of_nested_closed_intervals_unnested_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms intersection_of_nested_closed_intervals_unnested_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.intersection_of_nested_closed_intervals_empty_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms intersection_of_nested_closed_intervals_empty_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks
