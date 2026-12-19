-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Prod

/-!
# Volume: Mathematics - Real Analysis 1
# Chapter: Module 1 - Chapter 3 - Cartesian Products and Relations
# Target: Theorem: Left-Distributivity of Cartesian Products over Unions
# Markdown Proof: [[Proof of the Left-Distributivity of Cartesian Products Over Unions]]
# Primary Source: Paul R. Halmos, *Naive Set Theory*, 1960, Section 6 (ISBN: 978-0-387-90092-6)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 using
  Mathlib's canonical set Cartesian product `Set.prod` (`×ˢ`). Additional Lean-only technical
  typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Left-Distributivity of Cartesian Products over Unions:
`(X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y`.
-/
theorem left_distributivity_of_cartesian_products_over_unions
    {α β : Type*}
    (X Z : Set α)
    (Y : Set β) :
    (X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y := by
  -- Milestone 1: Forward inclusion `(X ×ˢ Y) ∪ (Z ×ˢ Y) ⊆ (X ∪ Z) ×ˢ Y`.
  have h_fwd : (X ×ˢ Y) ∪ (Z ×ˢ Y) ⊆ (X ∪ Z) ×ˢ Y := by
    rintro ⟨a, b⟩ h_mem
    rcases h_mem with ⟨haX, hbY⟩ | ⟨haZ, hbY⟩
    · exact ⟨Or.inl haX, hbY⟩
    · exact ⟨Or.inr haZ, hbY⟩
  -- Milestone 2: Reverse inclusion `(X ∪ Z) ×ˢ Y ⊆ (X ×ˢ Y) ∪ (Z ×ˢ Y)`.
  have h_rev : (X ∪ Z) ×ˢ Y ⊆ (X ×ˢ Y) ∪ (Z ×ˢ Y) := by
    rintro ⟨a, b⟩ ⟨haXZ, hbY⟩
    rcases haXZ with haX | haZ
    · exact Or.inl ⟨haX, hbY⟩
    · exact Or.inr ⟨haZ, hbY⟩
  -- Milestone 3: Mutual subset inclusion establishes set equality.
  exact Set.Subset.antisymm h_fwd h_rev

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy of `left_distributivity_of_cartesian_products_over_unions`
using concrete distinct non-empty sets in `ℕ`.
-/
lemma left_distributivity_of_cartesian_products_over_unions_witness :
    ∃ (X Z Y : Set ℕ),
      X.Nonempty ∧
      Z.Nonempty ∧
      Y.Nonempty ∧
      X ≠ Z ∧
      ((X ×ˢ Y) ∪ (Z ×ˢ Y)).Nonempty ∧
      (X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y := by
  refine ⟨{0}, {1}, {2, 3},
    ⟨0, Set.mem_singleton 0⟩,
    ⟨1, Set.mem_singleton 1⟩,
    ⟨2, Set.mem_insert 2 {3}⟩,
    ?_,
    ⟨(0, 2), Or.inl ⟨Set.mem_singleton 0, Set.mem_insert 2 {3}⟩⟩,
    left_distributivity_of_cartesian_products_over_unions {0} {1} {2, 3}⟩
  intro h_eq
  have h0 : (0 : ℕ) ∈ ({1} : Set ℕ) := by
    rw [← h_eq]
    exact Set.mem_singleton 0
  exact Nat.zero_ne_one (Set.mem_singleton_iff.mp h0)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.left_distributivity_of_cartesian_products_over_unions' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms left_distributivity_of_cartesian_products_over_unions

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.left_distributivity_of_cartesian_products_over_unions_witness' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms left_distributivity_of_cartesian_products_over_unions_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3
