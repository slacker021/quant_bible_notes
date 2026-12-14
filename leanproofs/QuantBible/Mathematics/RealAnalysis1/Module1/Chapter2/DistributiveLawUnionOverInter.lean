import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Distributive Law of Union over Intersection (Proposition 2)

Formalization of Proposition 2 from "Proof of the Distributive Laws of Intersection and Union":
for any ambient type `α` (representing the ambient set `M`) and arbitrary subsets
`A B C : Set α`,
`A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`.

The proof proceeds by mutual inclusion (`Set.Subset.antisymm`, the Principle of Extensionality):
1. **Forward inclusion**: `A ∪ (B ∩ C) ⊆ (A ∪ B) ∩ (A ∪ C)` via disjunction
   elimination on `x ∈ A ∪ (B ∩ C)`.
2. **Reverse inclusion**: `(A ∪ B) ∩ (A ∪ C) ⊆ A ∪ (B ∩ C)` via the law of excluded
   middle on `x ∈ A`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2.DistributiveLawUnionOverInter

/-- **Forward Inclusion**: For any ambient type `α` and subsets `A B C : Set α`,
`A ∪ (B ∩ C) ⊆ (A ∪ B) ∩ (A ∪ C)`. -/
theorem union_inter_subset {α : Type*} (A B C : Set α) :
    A ∪ (B ∩ C) ⊆ (A ∪ B) ∩ (A ∪ C) := by
  rw [Set.subset_def]
  intro x hx
  have hxOr : x ∈ A ∨ x ∈ B ∩ C := by
    rw [Set.mem_union] at hx
    exact hx
  have hPair : x ∈ A ∪ B ∧ x ∈ A ∪ C := by
    cases hxOr with
    | inl hxA =>
      have hxAB : x ∈ A ∪ B := by
        rw [Set.mem_union]
        exact Or.inl hxA
      have hxAC : x ∈ A ∪ C := by
        rw [Set.mem_union]
        exact Or.inl hxA
      exact ⟨hxAB, hxAC⟩
    | inr hxBC =>
      have hxBAndC : x ∈ B ∧ x ∈ C := by
        rw [Set.mem_inter_iff] at hxBC
        exact hxBC
      have hxAB : x ∈ A ∪ B := by
        rw [Set.mem_union]
        exact Or.inr hxBAndC.1
      have hxAC : x ∈ A ∪ C := by
        rw [Set.mem_union]
        exact Or.inr hxBAndC.2
      exact ⟨hxAB, hxAC⟩
  rw [Set.mem_inter_iff]
  exact hPair

/-- **Reverse Inclusion**: For any ambient type `α` and subsets `A B C : Set α`,
`(A ∪ B) ∩ (A ∪ C) ⊆ A ∪ (B ∩ C)`. -/
theorem subset_union_inter {α : Type*} (A B C : Set α) :
    (A ∪ B) ∩ (A ∪ C) ⊆ A ∪ (B ∩ C) := by
  rw [Set.subset_def]
  intro x hx
  have hxInter : x ∈ A ∪ B ∧ x ∈ A ∪ C := by
    rw [Set.mem_inter_iff] at hx
    exact hx
  cases Classical.em (x ∈ A) with
  | inl hxA =>
    rw [Set.mem_union]
    exact Or.inl hxA
  | inr hxNotA =>
    have hxB : x ∈ B := by
      have hxAB := hxInter.1
      rw [Set.mem_union] at hxAB
      exact hxAB.resolve_left hxNotA
    have hxC : x ∈ C := by
      have hxAC := hxInter.2
      rw [Set.mem_union] at hxAC
      exact hxAC.resolve_left hxNotA
    have hxBC : x ∈ B ∩ C := by
      rw [Set.mem_inter_iff]
      exact ⟨hxB, hxC⟩
    rw [Set.mem_union]
    exact Or.inr hxBC

/-- **Proposition 2 (Distributive Law of Union over Intersection)**:
For any ambient type `α` and subsets `A B C : Set α`,
`A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`. -/
theorem union_inter_distrib_left {α : Type*} (A B C : Set α) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  have hFwd : A ∪ (B ∩ C) ⊆ (A ∪ B) ∩ (A ∪ C) := union_inter_subset A B C
  have hRev : (A ∪ B) ∩ (A ∪ C) ⊆ A ∪ (B ∩ C) := subset_union_inter A B C
  exact Set.Subset.antisymm hFwd hRev

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2.DistributiveLawUnionOverInter
