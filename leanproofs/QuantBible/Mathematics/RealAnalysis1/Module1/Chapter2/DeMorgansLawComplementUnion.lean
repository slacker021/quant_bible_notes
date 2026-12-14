import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# De Morgan's Law for the Complement of a Union (Proposition 1)

Formalization of Proposition 1 from *Proof of de Morgan's Laws of Set Complements*:
for an ambient universal set `M : Set α` and arbitrary sets `A B : Set α`,
`M \ (A ∪ B) = (M \ A) ∩ (M \ B)`, proved via mutual inclusion (`Forward Inclusion`
and `Reverse Inclusion`) and set extensionality.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2.DeMorgansLawComplementUnion

/-- **Forward Inclusion**: Every element of `M \ (A ∪ B)` lies in `(M \ A) ∩ (M \ B)`. -/
theorem complement_union_subset {α : Type*} (M A B : Set α) :
    M \ (A ∪ B) ⊆ (M \ A) ∩ (M \ B) := by
  rw [Set.subset_def]
  intro x hx
  have h1 : x ∈ M ∧ x ∉ A ∪ B :=
    (Iff.rfl : x ∈ M \ (A ∪ B) ↔ x ∈ M ∧ x ∉ A ∪ B).mp hx
  have h2 : x ∉ A ∧ x ∉ B := by
    have hNotDisj : ¬ (x ∈ A ∨ x ∈ B) := by
      rw [← Set.mem_union]
      exact h1.2
    exact not_or.mp hNotDisj
  have h3 : (x ∈ M ∧ x ∉ A) ∧ (x ∈ M ∧ x ∉ B) :=
    ⟨⟨h1.1, h2.1⟩, ⟨h1.1, h2.2⟩⟩
  have h4 : x ∈ M \ A ∧ x ∈ M \ B :=
    ⟨(Iff.rfl : x ∈ M \ A ↔ x ∈ M ∧ x ∉ A).mpr h3.1,
     (Iff.rfl : x ∈ M \ B ↔ x ∈ M ∧ x ∉ B).mpr h3.2⟩
  rw [Set.mem_inter_iff]
  exact h4

/-- **Reverse Inclusion**: Every element of `(M \ A) ∩ (M \ B)` lies in `M \ (A ∪ B)`. -/
theorem subset_complement_union {α : Type*} (M A B : Set α) :
    (M \ A) ∩ (M \ B) ⊆ M \ (A ∪ B) := by
  rw [Set.subset_def]
  intro x hx
  have h7 : x ∈ M \ A ∧ x ∈ M \ B := by
    rwa [Set.mem_inter_iff] at hx
  have h8 : (x ∈ M ∧ x ∉ A) ∧ (x ∈ M ∧ x ∉ B) :=
    ⟨(Iff.rfl : x ∈ M \ A ↔ x ∈ M ∧ x ∉ A).mp h7.1,
     (Iff.rfl : x ∈ M \ B ↔ x ∈ M ∧ x ∉ B).mp h7.2⟩
  have h9 : x ∈ M ∧ (x ∉ A ∧ x ∉ B) :=
    ⟨h8.1.1, ⟨h8.1.2, h8.2.2⟩⟩
  have h10 : x ∉ A ∪ B := by
    have hNotDisj : ¬ (x ∈ A ∨ x ∈ B) := not_or.mpr h9.2
    rw [Set.mem_union]
    exact hNotDisj
  have h11 : x ∈ M \ (A ∪ B) :=
    (Iff.rfl : x ∈ M \ (A ∪ B) ↔ x ∈ M ∧ x ∉ A ∪ B).mpr ⟨h9.1, h10⟩
  exact h11

/-- **Proposition 1 (De Morgan's Law for Complement of a Union)**:
For any ambient set `M : Set α` and sets `A B : Set α`,
`M \ (A ∪ B) = (M \ A) ∩ (M \ B)`. -/
theorem complement_union_eq {α : Type*} (M A B : Set α) :
    M \ (A ∪ B) = (M \ A) ∩ (M \ B) :=
  Set.Subset.antisymm
    (complement_union_subset M A B)
    (subset_complement_union M A B)

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2.DeMorgansLawComplementUnion
