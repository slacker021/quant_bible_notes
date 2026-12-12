import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Prod

set_option linter.style.header false

/-!
# Distributivity of Cartesian Products Over Intersections

This file formalizes the proofs of the distributivity of Cartesian products over set
intersections: `(X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y')`.

Both proof methods from the notes are formalized:
1. **Method 1 (Mutual Subset Inclusion):** Proving both inclusions
   `(X ×ˢ Y) ∩ (X' ×ˢ Y') ⊆ (X ∩ X') ×ˢ (Y ∩ Y')` and
   `(X ∩ X') ×ˢ (Y ∩ Y') ⊆ (X ×ˢ Y) ∩ (X' ×ˢ Y')`, and concluding equality via
   `Set.Subset.antisymm`.
2. **Method 2 (Predicate Logic Equivalence):** Proving the membership equivalence for every
   ordered pair `(a, b)` via a chain of logical equivalences, and concluding equality via
   extensionality (`Set.ext`).
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3
namespace DistributivityOfCartesianProductsOverIntersections

/-- **Method 1 (Forward Inclusion):** For any sets `X X' : Set α` and `Y Y' : Set β`,
`(X ×ˢ Y) ∩ (X' ×ˢ Y') ⊆ (X ∩ X') ×ˢ (Y ∩ Y')`. The empty-set case holds vacuously
under universal quantification over `z ∈ (X ×ˢ Y) ∩ (X' ×ˢ Y')`. -/
theorem prod_inter_prod_subset {α β : Type*} (X X' : Set α) (Y Y' : Set β) :
    (X ×ˢ Y) ∩ (X' ×ˢ Y') ⊆ (X ∩ X') ×ˢ (Y ∩ Y') := by
  intro z hz
  cases z with
  | mk a b =>
    -- Step (1): definition of set intersection
    have h1 : (a, b) ∈ X ×ˢ Y ∧ (a, b) ∈ X' ×ˢ Y' := by
      rw [Set.mem_inter_iff] at hz
      exact hz
    -- Step (2): definition of Cartesian product and ordered pair equality
    have h2 : (a ∈ X ∧ b ∈ Y) ∧ (a ∈ X' ∧ b ∈ Y') := by
      rw [Set.mem_prod, Set.mem_prod] at h1
      exact h1
    -- Step (3): associativity and commutativity of logical conjunction
    have h3 : (a ∈ X ∧ a ∈ X') ∧ (b ∈ Y ∧ b ∈ Y') :=
      ⟨⟨h2.1.1, h2.2.1⟩, ⟨h2.1.2, h2.2.2⟩⟩
    -- Step (4): definition of set intersection
    have h4 : a ∈ X ∩ X' ∧ b ∈ Y ∩ Y' := by
      rw [Set.mem_inter_iff, Set.mem_inter_iff]
      exact h3
    -- Step (5): definition of Cartesian product
    rw [Set.mem_prod]
    exact h4

/-- **Method 1 (Reverse Inclusion):** For any sets `X X' : Set α` and `Y Y' : Set β`,
`(X ∩ X') ×ˢ (Y ∩ Y') ⊆ (X ×ˢ Y) ∩ (X' ×ˢ Y')`. The empty-set case holds vacuously
under universal quantification over `z ∈ (X ∩ X') ×ˢ (Y ∩ Y')`. -/
theorem subset_prod_inter_prod {α β : Type*} (X X' : Set α) (Y Y' : Set β) :
    (X ∩ X') ×ˢ (Y ∩ Y') ⊆ (X ×ˢ Y) ∩ (X' ×ˢ Y') := by
  intro z hz
  cases z with
  | mk a b =>
    -- Step (7): definition of Cartesian product and ordered pair equality
    have h7 : a ∈ X ∩ X' ∧ b ∈ Y ∩ Y' := by
      rw [Set.mem_prod] at hz
      exact hz
    -- Step (8): definition of set intersection
    have h8 : (a ∈ X ∧ a ∈ X') ∧ (b ∈ Y ∧ b ∈ Y') := by
      rw [Set.mem_inter_iff, Set.mem_inter_iff] at h7
      exact h7
    -- Step (9): associativity and commutativity of logical conjunction
    have h9 : (a ∈ X ∧ b ∈ Y) ∧ (a ∈ X' ∧ b ∈ Y') :=
      ⟨⟨h8.1.1, h8.2.1⟩, ⟨h8.1.2, h8.2.2⟩⟩
    -- Step (10): definition of Cartesian product
    have h10 : (a, b) ∈ X ×ˢ Y ∧ (a, b) ∈ X' ×ˢ Y' := by
      rw [Set.mem_prod, Set.mem_prod]
      exact h9
    -- Step (11): definition of set intersection
    rw [Set.mem_inter_iff]
    exact h10

/-- **Method 1 (Mutual Subset Inclusion):** Distributivity of Cartesian products over
intersections, `(X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y')`, proved by mutual subset
inclusion (`prod_inter_prod_subset` and `subset_prod_inter_prod`) and extensionality. -/
theorem prod_inter_prod_eq_method1 {α β : Type*} (X X' : Set α) (Y Y' : Set β) :
    (X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y') :=
  Set.Subset.antisymm
    (prod_inter_prod_subset X X' Y Y')
    (subset_prod_inter_prod X X' Y Y')

/-- **Method 2 (Membership Equivalence):** For every ordered pair `(a, b) : α × β`,
membership in `(X ×ˢ Y) ∩ (X' ×ˢ Y')` is logically equivalent to membership in
`(X ∩ X') ×ˢ (Y ∩ Y')` via a chain of equivalences. -/
theorem mem_prod_inter_prod_iff {α β : Type*} (X X' : Set α) (Y Y' : Set β)
    (a : α) (b : β) :
    (a, b) ∈ (X ×ˢ Y) ∩ (X' ×ˢ Y') ↔ (a, b) ∈ (X ∩ X') ×ˢ (Y ∩ Y') := by
  calc
    (a, b) ∈ (X ×ˢ Y) ∩ (X' ×ˢ Y') ↔ (a, b) ∈ X ×ˢ Y ∧ (a, b) ∈ X' ×ˢ Y' := by
      rw [Set.mem_inter_iff]
    _ ↔ (a ∈ X ∧ b ∈ Y) ∧ (a ∈ X' ∧ b ∈ Y') := by
      rw [Set.mem_prod, Set.mem_prod]
    _ ↔ (a ∈ X ∧ a ∈ X') ∧ (b ∈ Y ∧ b ∈ Y') :=
      ⟨fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩,
       fun h ↦ ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩⟩
    _ ↔ a ∈ X ∩ X' ∧ b ∈ Y ∩ Y' := by
      rw [Set.mem_inter_iff, Set.mem_inter_iff]
    _ ↔ (a, b) ∈ (X ∩ X') ×ˢ (Y ∩ Y') := by
      rw [Set.mem_prod]

/-- **Method 2 (Predicate Logic Equivalence):** Distributivity of Cartesian products over
intersections, `(X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y')`, proved by applying set
extensionality (`Set.ext`) to `mem_prod_inter_prod_iff` for every `z = (a, b)`. -/
theorem prod_inter_prod_eq_method2 {α β : Type*} (X X' : Set α) (Y Y' : Set β) :
    (X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y') := by
  apply Set.ext
  intro z
  cases z with
  | mk a b => exact mem_prod_inter_prod_iff X X' Y Y' a b

/-- Distributivity of Cartesian products over set intersections:
`(X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y')`. -/
theorem prod_inter_prod_eq {α β : Type*} (X X' : Set α) (Y Y' : Set β) :
    (X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y') :=
  prod_inter_prod_eq_method1 X X' Y Y'

end DistributivityOfCartesianProductsOverIntersections
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3
