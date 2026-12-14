import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Elementary Lemma of Set Complementation (Lemma 1: Union Inclusion)

Formalization of Lemma 1 from *Proof of Elementary Lemma of Set Complementation*:
for any ambient type `M` and sets `A B S : Set M`,
`(A ⊆ S ∧ B ⊆ S) ↔ A ∪ B ⊆ S`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2
namespace ComplementationLemma1UnionInclusion

/-- Forward direction of Lemma 1: if `A ⊆ S` and `B ⊆ S`, then `A ∪ B ⊆ S`. -/
theorem forward_direction {M : Type*} {A B S : Set M}
    (h : A ⊆ S ∧ B ⊆ S) : A ∪ B ⊆ S := by
  have hA : A ⊆ S := h.1
  have hB : B ⊆ S := h.2
  cases Classical.em (A ∪ B = ∅) with
  | inl hEmpty =>
    rw [hEmpty]
    intro x hx
    rw [Set.mem_empty_iff_false] at hx
    exact False.elim hx
  | inr _ =>
    intro x hx
    rw [Set.mem_union] at hx
    cases hx with
    | inl hxA => exact hA hxA
    | inr hxB => exact hB hxB

/-- Constituent inclusion step: `A ⊆ A ∪ B` and `B ⊆ A ∪ B`. -/
theorem subset_union_both {M : Type*} (A B : Set M) :
    A ⊆ A ∪ B ∧ B ⊆ A ∪ B := by
  constructor
  · intro x hx
    rw [Set.mem_union]
    exact Or.inl hx
  · intro x hx
    rw [Set.mem_union]
    exact Or.inr hx

/-- Transitivity of the subset relation on `Set M`. -/
theorem subset_trans {M : Type*} {X Y Z : Set M}
    (hXY : X ⊆ Y) (hYZ : Y ⊆ Z) : X ⊆ Z := by
  intro x hx
  exact hYZ (hXY hx)

/-- Reverse direction of Lemma 1: if `A ∪ B ⊆ S`, then `A ⊆ S` and `B ⊆ S`. -/
theorem reverse_direction {M : Type*} {A B S : Set M}
    (h : A ∪ B ⊆ S) : A ⊆ S ∧ B ⊆ S := by
  have hUnion : A ⊆ A ∪ B ∧ B ⊆ A ∪ B := subset_union_both A B
  exact ⟨subset_trans hUnion.1 h, subset_trans hUnion.2 h⟩

/-- Equivalence (Lemma 1): `(A ⊆ S ∧ B ⊆ S) ↔ (A ∪ B ⊆ S)`. -/
theorem union_subset_iff {M : Type*} {A B S : Set M} :
    (A ⊆ S ∧ B ⊆ S) ↔ A ∪ B ⊆ S :=
  ⟨forward_direction, reverse_direction⟩

end ComplementationLemma1UnionInclusion
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2
