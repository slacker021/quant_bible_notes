import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Distributive Law of Intersection over Union

Formalization of Proposition 1 from
"Proof of the Distributive Laws of Intersection and Union":
for an ambient set represented by type `α` and arbitrary subsets `A B C : Set α`,
`A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)`.

The proof follows the mutual inclusion structure (Forward Inclusion, Reverse Inclusion,
and Extensionality via `Set.Subset.antisymm`), including the vacuous empty-set case in each
inclusion.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2.DistributiveLawInterOverUnion

/-- **Forward Inclusion**: For any type `α` and sets `A B C : Set α`,
`A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C)`. -/
theorem distributive_law_inter_over_union_forward
    {α : Type*} (A B C : Set α) :
    A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C) := by
  by_cases hEmpty : A ∩ (B ∪ C) = ∅
  · rw [hEmpty]
    exact Set.empty_subset ((A ∩ B) ∪ (A ∩ C))
  · intro x hx
    rw [Set.mem_inter_iff] at hx
    have hxA : x ∈ A := hx.1
    have hBC : x ∈ B ∪ C := hx.2
    rw [Set.mem_union] at hBC
    have hxCases : x ∈ A ∩ B ∨ x ∈ A ∩ C := by
      cases hBC with
      | inl hxB =>
        left
        rw [Set.mem_inter_iff]
        exact ⟨hxA, hxB⟩
      | inr hxC =>
        right
        rw [Set.mem_inter_iff]
        exact ⟨hxA, hxC⟩
    rw [Set.mem_union]
    exact hxCases

/-- **Reverse Inclusion**: For any type `α` and sets `A B C : Set α`,
`(A ∩ B) ∪ (A ∩ C) ⊆ A ∩ (B ∪ C)`. -/
theorem distributive_law_inter_over_union_reverse
    {α : Type*} (A B C : Set α) :
    (A ∩ B) ∪ (A ∩ C) ⊆ A ∩ (B ∪ C) := by
  by_cases hEmpty : (A ∩ B) ∪ (A ∩ C) = ∅
  · rw [hEmpty]
    exact Set.empty_subset (A ∩ (B ∪ C))
  · intro x hx
    rw [Set.mem_union] at hx
    have hxExpanded : (x ∈ A ∧ x ∈ B) ∨ (x ∈ A ∧ x ∈ C) := by
      cases hx with
      | inl hxAB =>
        rw [Set.mem_inter_iff] at hxAB
        exact Or.inl hxAB
      | inr hxAC =>
        rw [Set.mem_inter_iff] at hxAC
        exact Or.inr hxAC
    have hxFactored : x ∈ A ∧ x ∈ B ∪ C := by
      cases hxExpanded with
      | inl hAB =>
        refine ⟨hAB.1, ?_⟩
        rw [Set.mem_union]
        exact Or.inl hAB.2
      | inr hAC =>
        refine ⟨hAC.1, ?_⟩
        rw [Set.mem_union]
        exact Or.inr hAC.2
    rw [Set.mem_inter_iff]
    exact hxFactored

/-- **Proposition 1 (Distributive Law of Intersection over Union)**:
For an ambient set `α` and arbitrary subsets `A B C : Set α`,
`A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)`. -/
theorem distributive_law_inter_over_union
    {α : Type*} (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) :=
  Set.Subset.antisymm
    (distributive_law_inter_over_union_forward A B C)
    (distributive_law_inter_over_union_reverse A B C)

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2.DistributiveLawInterOverUnion
