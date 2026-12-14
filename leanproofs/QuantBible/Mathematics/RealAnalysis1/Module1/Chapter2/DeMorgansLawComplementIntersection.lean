import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# De Morgan's Law of Set Complements: Complement of an Intersection

Formalization of Proposition 2 from "Proof of de Morgan's Laws of Set Complements":
for an ambient universal set `M : Set α` and arbitrary sets `A B : Set α` (in particular
subsets of `M`), the relative complement of their intersection satisfies
`M \ (A ∩ B) = (M \ A) ∪ (M \ B)`.

The proof follows the mutual inclusion structure (Forward Inclusion, Reverse Inclusion,
and Extensionality via `Set.Subset.antisymm`).
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2
namespace DeMorgansLawComplementIntersection

/-- **Forward Inclusion**: For any ambient set `M : Set α` and sets `A B : Set α`,
`M \ (A ∩ B) ⊆ (M \ A) ∪ (M \ B)`. -/
theorem de_morgans_law_complement_intersection_forward
    {α : Type*} (M A B : Set α) :
    M \ (A ∩ B) ⊆ (M \ A) ∪ (M \ B) := by
  intro x hx
  have hxDiff : x ∈ M ∧ x ∉ A ∩ B :=
    (Iff.rfl : x ∈ M \ (A ∩ B) ↔ x ∈ M ∧ x ∉ A ∩ B).mp hx
  have hxM : x ∈ M := hxDiff.1
  have hxNotInter : x ∉ A ∩ B := hxDiff.2
  have hxNotMem : x ∉ A ∨ x ∉ B := by
    apply not_and_or.mp
    intro hAnd
    apply hxNotInter
    rw [Set.mem_inter_iff]
    exact hAnd
  have hxDist : (x ∈ M ∧ x ∉ A) ∨ (x ∈ M ∧ x ∉ B) := by
    cases hxNotMem with
    | inl hxNotA => exact Or.inl ⟨hxM, hxNotA⟩
    | inr hxNotB => exact Or.inr ⟨hxM, hxNotB⟩
  have hxDisj : x ∈ M \ A ∨ x ∈ M \ B := by
    cases hxDist with
    | inl hA =>
      exact Or.inl ((Iff.rfl : x ∈ M \ A ↔ x ∈ M ∧ x ∉ A).mpr hA)
    | inr hB =>
      exact Or.inr ((Iff.rfl : x ∈ M \ B ↔ x ∈ M ∧ x ∉ B).mpr hB)
  rw [Set.mem_union]
  exact hxDisj

/-- **Reverse Inclusion**: For any ambient set `M : Set α` and sets `A B : Set α`,
`(M \ A) ∪ (M \ B) ⊆ M \ (A ∩ B)`. -/
theorem de_morgans_law_complement_intersection_reverse
    {α : Type*} (M A B : Set α) :
    (M \ A) ∪ (M \ B) ⊆ M \ (A ∩ B) := by
  intro x hx
  rw [Set.mem_union] at hx
  have hxExpanded : (x ∈ M ∧ x ∉ A) ∨ (x ∈ M ∧ x ∉ B) := by
    cases hx with
    | inl hA =>
      exact Or.inl ((Iff.rfl : x ∈ M \ A ↔ x ∈ M ∧ x ∉ A).mp hA)
    | inr hB =>
      exact Or.inr ((Iff.rfl : x ∈ M \ B ↔ x ∈ M ∧ x ∉ B).mp hB)
  have hxFactored : x ∈ M ∧ (x ∉ A ∨ x ∉ B) := by
    cases hxExpanded with
    | inl hA => exact ⟨hA.1, Or.inl hA.2⟩
    | inr hB => exact ⟨hB.1, Or.inr hB.2⟩
  have hxNotInter : x ∉ A ∩ B := by
    have hNotAnd : ¬ (x ∈ A ∧ x ∈ B) := not_and_or.mpr hxFactored.2
    intro hInter
    rw [Set.mem_inter_iff] at hInter
    exact hNotAnd hInter
  exact (Iff.rfl : x ∈ M \ (A ∩ B) ↔ x ∈ M ∧ x ∉ A ∩ B).mpr
    ⟨hxFactored.1, hxNotInter⟩

/-- **Proposition 2 (De Morgan's Law for Complement of an Intersection)**:
For an ambient universal set `M : Set α` and arbitrary sets `A B : Set α`,
`M \ (A ∩ B) = (M \ A) ∪ (M \ B)`. -/
theorem de_morgans_law_complement_intersection
    {α : Type*} (M A B : Set α) :
    M \ (A ∩ B) = (M \ A) ∪ (M \ B) :=
  Set.Subset.antisymm
    (de_morgans_law_complement_intersection_forward M A B)
    (de_morgans_law_complement_intersection_reverse M A B)

end DeMorgansLawComplementIntersection
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2
