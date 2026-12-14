import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Prod

set_option linter.style.header false

/-!
# Left-Distributivity of Cartesian Products over Unions

This file formalizes Proof 14 (`Proof of the Left-Distributivity of Cartesian Products Over
Unions.md`) for arbitrary sets `X, Z : Set α` and `Y : Set β`:
`(X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y`.

Two proof methods from the notes are formalized:
1. **Method 1 (Mutual Subset Inclusion):** Prove
   `(X ×ˢ Y) ∪ (Z ×ˢ Y) ⊆ (X ∪ Z) ×ˢ Y` and
   `(X ∪ Z) ×ˢ Y ⊆ (X ×ˢ Y) ∪ (Z ×ˢ Y)` separately, then conclude by
   `Set.Subset.antisymm`.
2. **Method 2 (Predicate Logic Equivalence):** Establish the reversible equivalence chain
   `(a, b) ∈ (X ∪ Z) ×ˢ Y ↔ (a, b) ∈ (X ×ˢ Y) ∪ (Z ×ˢ Y)` and conclude by `Set.ext`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3
namespace LeftDistributivityOfCartesianProductsOverUnions

/-- Forward inclusion of Method 1: `(X ×ˢ Y) ∪ (Z ×ˢ Y) ⊆ (X ∪ Z) ×ˢ Y`. -/
theorem left_distributivity_forward {α β : Type*} (X Z : Set α) (Y : Set β) :
    (X ×ˢ Y) ∪ (Z ×ˢ Y) ⊆ (X ∪ Z) ×ˢ Y := by
  intro p hp
  cases p with
  | mk a b =>
    rw [Set.mem_union] at hp
    cases hp with
    | inl hxy =>
      rw [Set.mem_prod] at hxy
      have ha : a ∈ X := hxy.1
      have hb : b ∈ Y := hxy.2
      have hxz : a ∈ X ∪ Z := by
        rw [Set.mem_union]
        exact Or.inl ha
      rw [Set.mem_prod]
      exact ⟨hxz, hb⟩
    | inr hzy =>
      rw [Set.mem_prod] at hzy
      have ha : a ∈ Z := hzy.1
      have hb : b ∈ Y := hzy.2
      have hxz : a ∈ X ∪ Z := by
        rw [Set.mem_union]
        exact Or.inr ha
      rw [Set.mem_prod]
      exact ⟨hxz, hb⟩

/-- Reverse inclusion of Method 1: `(X ∪ Z) ×ˢ Y ⊆ (X ×ˢ Y) ∪ (Z ×ˢ Y)`. -/
theorem left_distributivity_reverse {α β : Type*} (X Z : Set α) (Y : Set β) :
    (X ∪ Z) ×ˢ Y ⊆ (X ×ˢ Y) ∪ (Z ×ˢ Y) := by
  intro p hp
  cases p with
  | mk a b =>
    rw [Set.mem_prod] at hp
    have haz : a ∈ X ∪ Z := hp.1
    have hb : b ∈ Y := hp.2
    rw [Set.mem_union] at haz
    cases haz with
    | inl ha =>
      have hxy : (a, b) ∈ X ×ˢ Y := by
        rw [Set.mem_prod]
        exact ⟨ha, hb⟩
      rw [Set.mem_union]
      exact Or.inl hxy
    | inr hz =>
      have hzy : (a, b) ∈ Z ×ˢ Y := by
        rw [Set.mem_prod]
        exact ⟨hz, hb⟩
      rw [Set.mem_union]
      exact Or.inr hzy

/-- Method 1 (Mutual Subset Inclusion): `(X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y`. -/
theorem left_distributivity_method1 {α β : Type*} (X Z : Set α) (Y : Set β) :
    (X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y :=
  Set.Subset.antisymm (left_distributivity_forward X Z Y) (left_distributivity_reverse X Z Y)

/-- Predicate logic equivalence chain of Method 2:
`(a, b) ∈ (X ∪ Z) ×ˢ Y ↔ (a, b) ∈ (X ×ˢ Y) ∪ (Z ×ˢ Y)`. -/
theorem mem_prod_union_iff {α β : Type*} (X Z : Set α) (Y : Set β) (a : α) (b : β) :
    (a, b) ∈ (X ∪ Z) ×ˢ Y ↔ (a, b) ∈ (X ×ˢ Y) ∪ (Z ×ˢ Y) := by
  calc
    (a, b) ∈ (X ∪ Z) ×ˢ Y ↔ a ∈ X ∪ Z ∧ b ∈ Y := Set.mem_prod
    _ ↔ (a ∈ X ∨ a ∈ Z) ∧ b ∈ Y := by rw [Set.mem_union]
    _ ↔ (a ∈ X ∧ b ∈ Y) ∨ (a ∈ Z ∧ b ∈ Y) :=
      ⟨fun ⟨h, hb⟩ ↦
        h.elim (fun ha ↦ Or.inl ⟨ha, hb⟩) (fun hz ↦ Or.inr ⟨hz, hb⟩),
       fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ ⟨Or.inl ha, hb⟩)
        (fun ⟨hz, hb⟩ ↦ ⟨Or.inr hz, hb⟩)⟩
    _ ↔ (a, b) ∈ X ×ˢ Y ∨ (a, b) ∈ Z ×ˢ Y :=
      ⟨fun h ↦ h.elim (fun ⟨ha, hb⟩ ↦ Or.inl (Set.mem_prod.mpr ⟨ha, hb⟩))
        (fun ⟨hz, hb⟩ ↦ Or.inr (Set.mem_prod.mpr ⟨hz, hb⟩)),
       fun h ↦ h.elim (fun hxy ↦ Or.inl (Set.mem_prod.mp hxy))
        (fun hzy ↦ Or.inr (Set.mem_prod.mp hzy))⟩
    _ ↔ (a, b) ∈ (X ×ˢ Y) ∪ (Z ×ˢ Y) := by rw [Set.mem_union]

/-- Method 2 (Predicate Logic Equivalence): `(X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y`. -/
theorem left_distributivity_method2 {α β : Type*} (X Z : Set α) (Y : Set β) :
    (X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y := by
  apply Set.ext
  intro p
  cases p with
  | mk a b => exact (mem_prod_union_iff X Z Y a b).symm

end LeftDistributivityOfCartesianProductsOverUnions
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3
