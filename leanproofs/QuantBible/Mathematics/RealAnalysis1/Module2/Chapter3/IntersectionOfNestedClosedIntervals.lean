-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.LeastUpperBoundPrinciple
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.GreatestLowerBoundPrinciple

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 3 - Basic Lemmas Connected with the Completeness of the Real Numbers
# Target: Lemma: Intersection of a System of Nested Closed Intervals
# Markdown Proof: [[Proof of the Intersection of Nested Closed Intervals]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.3 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3

open QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas

/--
Deduces endpoint ordering `a₁ ≤ b₂` from two nested non-empty closed intervals
`[a₁, b₁]` and `[a₂, b₂]`.
-/
private lemma nested_endpoints_le
    {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ ≤ b₁)
    (h₂ : a₂ ≤ b₂)
    (h_nest : Set.Icc a₁ b₁ ⊆ Set.Icc a₂ b₂ ∨ Set.Icc a₂ b₂ ⊆ Set.Icc a₁ b₁) :
    a₁ ≤ b₂ := by
  rcases h_nest with h_sub | h_sub
  · have ha₁_mem : a₁ ∈ Set.Icc a₁ b₁ := ⟨le_rfl, h₁⟩
    have ha₁_in₂ : a₁ ∈ Set.Icc a₂ b₂ := h_sub ha₁_mem
    exact ha₁_in₂.2
  · have hb₂_mem : b₂ ∈ Set.Icc a₂ b₂ := ⟨h₂, le_rfl⟩
    have hb₂_in₁ : b₂ ∈ Set.Icc a₁ b₁ := h_sub hb₂_mem
    exact hb₂_in₁.1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes that for any non-empty system `I` of nested closed intervals in `ℝ`,
the supremum `α` of the left endpoints and the infimum `β` of the right endpoints
exist and satisfy `α ≤ β`, and the intersection of all intervals in `I` equals `[α, β]`.
-/
theorem intersection_of_nested_closed_intervals
    (I : Set (Set ℝ))
    (h_nonempty : I.Nonempty)
    (h_intervals : ∀ J ∈ I, ∃ a b : ℝ, a ≤ b ∧ J = Set.Icc a b)
    (h_nested : ∀ J₁ ∈ I, ∀ J₂ ∈ I, J₁ ⊆ J₂ ∨ J₂ ⊆ J₁) :
    ∃ α β : ℝ,
      IsLUB {a : ℝ | ∃ b : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} α ∧
      IsGLB {b : ℝ | ∃ a : ℝ, a ≤ b ∧ Set.Icc a b ∈ I} β ∧
      α ≤ β ∧
      Set.Icc α β = ⋂ J ∈ I, J := by
  -- Define the sets `A` of left endpoints and `B` of right endpoints.
  let A : Set ℝ := {a : ℝ | ∃ b : ℝ, a ≤ b ∧ Set.Icc a b ∈ I}
  let B : Set ℝ := {b : ℝ | ∃ a : ℝ, a ≤ b ∧ Set.Icc a b ∈ I}
  -- Milestone 1: Verify that both `A` and `B` are non-empty because `I` is non-empty.
  obtain ⟨J₀, hJ₀⟩ := h_nonempty
  obtain ⟨a₀, b₀, hab₀, rfl⟩ := h_intervals J₀ hJ₀
  have hA_nonempty : A.Nonempty := ⟨a₀, b₀, hab₀, hJ₀⟩
  have hB_nonempty : B.Nonempty := ⟨b₀, a₀, hab₀, hJ₀⟩
  -- Milestone 2: Every left endpoint `a₁ ∈ A` is bounded above by every right endpoint `b₂ ∈ B`.
  have h_sep : ∀ a₁ ∈ A, ∀ b₂ ∈ B, a₁ ≤ b₂ := by
    intro a₁ ha₁ b₂ hb₂
    obtain ⟨b₁, hab₁, hI₁⟩ := ha₁
    obtain ⟨a₂, hab₂, hI₂⟩ := hb₂
    exact nested_endpoints_le hab₁ hab₂ (h_nested (Set.Icc a₁ b₁) hI₁ (Set.Icc a₂ b₂) hI₂)
  -- Milestone 3: Apply the Least Upper Bound and Greatest Lower Bound Principles.
  have hA_bdd : BddAbove A := by
    refine ⟨b₀, ?_⟩
    intro a₁ ha₁
    exact h_sep a₁ ha₁ b₀ ⟨a₀, hab₀, hJ₀⟩
  have hB_bdd : BddBelow B := by
    refine ⟨a₀, ?_⟩
    intro b₂ hb₂
    exact h_sep a₀ ⟨b₀, hab₀, hJ₀⟩ b₂ hb₂
  obtain ⟨α, hα_lub, _⟩ := least_upper_bound_principle A hA_nonempty hA_bdd
  obtain ⟨β, hβ_glb, _⟩ := greatest_lower_bound_principle B hB_nonempty hB_bdd
  -- Milestone 4: Establish `α ≤ β` and `a ≤ α ≤ β ≤ b` for every `[a, b] ∈ I`.
  have hα_le_B : ∀ b ∈ B, α ≤ b := by
    intro b hb
    have hb_upper : b ∈ upperBounds A := fun a ha => h_sep a ha b hb
    exact hα_lub.2 hb_upper
  have h_alpha_le_beta : α ≤ β := hβ_glb.2 hα_le_B
  have h_interval_bounds : ∀ a b : ℝ, a ≤ b → Set.Icc a b ∈ I → a ≤ α ∧ β ≤ b := by
    intro a b hab hI
    have ha_mem : a ∈ A := ⟨b, hab, hI⟩
    have hb_mem : b ∈ B := ⟨a, hab, hI⟩
    exact ⟨hα_lub.1 ha_mem, hβ_glb.1 hb_mem⟩
  -- Milestone 5: Forward inclusion `Set.Icc α β ⊆ ⋂ J ∈ I, J`.
  have h_fwd : Set.Icc α β ⊆ ⋂ J ∈ I, J := by
    intro x hx
    rw [Set.mem_iInter₂]
    intro J hJ
    obtain ⟨a, b, hab, rfl⟩ := h_intervals J hJ
    obtain ⟨ha_le_α, hβ_le_b⟩ := h_interval_bounds a b hab hJ
    exact ⟨le_trans ha_le_α hx.1, le_trans hx.2 hβ_le_b⟩
  -- Milestone 6: Reverse inclusion `(⋂ J ∈ I, J) ⊆ Set.Icc α β`.
  have h_rev : (⋂ J ∈ I, J) ⊆ Set.Icc α β := by
    intro x hx
    rw [Set.mem_iInter₂] at hx
    have hx_upper : x ∈ upperBounds A := by
      intro a ha
      obtain ⟨b, _, hI⟩ := ha
      have hx_in : x ∈ Set.Icc a b := hx (Set.Icc a b) hI
      exact hx_in.1
    have hx_lower : x ∈ lowerBounds B := by
      intro b hb
      obtain ⟨a, _, hI⟩ := hb
      have hx_in : x ∈ Set.Icc a b := hx (Set.Icc a b) hI
      exact hx_in.2
    exact ⟨hα_lub.2 hx_upper, hβ_glb.2 hx_lower⟩
  -- Combine both inclusions to conclude `Set.Icc α β = ⋂ J ∈ I, J`.
  exact ⟨α, β, hα_lub, hβ_glb, h_alpha_le_beta, Set.Subset.antisymm h_fwd h_rev⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `intersection_of_nested_closed_intervals` are jointly
satisfiable by a non-trivial system of two distinct nested closed intervals `[0, 2]` and
`[1/2, 3/2]`, with a non-empty intersection.
-/
lemma intersection_of_nested_closed_intervals_witness :
    ∃ I : Set (Set ℝ),
      I.Nonempty ∧
      (∀ J ∈ I, ∃ a b : ℝ, a ≤ b ∧ J = Set.Icc a b) ∧
      (∀ J₁ ∈ I, ∀ J₂ ∈ I, J₁ ⊆ J₂ ∨ J₂ ⊆ J₁) ∧
      I.Nontrivial ∧
      (⋂ J ∈ I, J).Nonempty := by
  let J₁ : Set ℝ := Set.Icc (0 : ℝ) 2
  let J₂ : Set ℝ := Set.Icc (1 / 2 : ℝ) (3 / 2)
  let I : Set (Set ℝ) := {J₁, J₂}
  refine ⟨I, ⟨J₁, Or.inl rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro J hJ
    rcases hJ with rfl | rfl
    · exact ⟨0, 2, by norm_num, rfl⟩
    · exact ⟨1 / 2, 3 / 2, by norm_num, rfl⟩
  · intro K₁ hK₁ K₂ hK₂
    rcases hK₁ with rfl | rfl <;> rcases hK₂ with rfl | rfl
    · exact Or.inl Set.Subset.rfl
    · right
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · left
      intro x hx
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact Or.inl Set.Subset.rfl
  · refine ⟨J₁, Or.inl rfl, J₂, Or.inr rfl, ?_⟩
    intro h_eq
    have h0_in₁ : (0 : ℝ) ∈ J₁ := ⟨by norm_num, by norm_num⟩
    rw [h_eq] at h0_in₁
    linarith [h0_in₁.1]
  · refine ⟨1, ?_⟩
    rw [Set.mem_iInter₂]
    intro J hJ
    rcases hJ with rfl | rfl
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.intersection_of_nested_closed_intervals' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms intersection_of_nested_closed_intervals

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.intersection_of_nested_closed_intervals_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms intersection_of_nested_closed_intervals_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3
