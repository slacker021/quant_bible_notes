-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Prod

/-!
# Volume: Mathematics - Real Analysis 1
# Chapter: Module 1 - Chapter 3 - Cartesian Products and Relations
# Target: Theorem: Distributivity of Cartesian Products over Intersections
# Markdown Proof: [[Proof of the Distributivity of Cartesian Products Over Intersections]]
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
Establishes Distributivity of Cartesian Products over Intersections:
`(X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y')`.
-/
theorem distributivity_of_cartesian_products_over_intersections
    {α β : Type*}
    (X X' : Set α)
    (Y Y' : Set β) :
    (X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y') := by
  -- Milestone 1: Forward inclusion `(X ×ˢ Y) ∩ (X' ×ˢ Y') ⊆ (X ∩ X') ×ˢ (Y ∩ Y')`.
  have h_fwd : (X ×ˢ Y) ∩ (X' ×ˢ Y') ⊆ (X ∩ X') ×ˢ (Y ∩ Y') := by
    rintro ⟨a, b⟩ ⟨⟨haX, hbY⟩, ⟨haX', hbY'⟩⟩
    have ha_inter : a ∈ X ∩ X' := ⟨haX, haX'⟩
    have hb_inter : b ∈ Y ∩ Y' := ⟨hbY, hbY'⟩
    exact ⟨ha_inter, hb_inter⟩
  -- Milestone 2: Reverse inclusion `(X ∩ X') ×ˢ (Y ∩ Y') ⊆ (X ×ˢ Y) ∩ (X' ×ˢ Y')`.
  have h_rev : (X ∩ X') ×ˢ (Y ∩ Y') ⊆ (X ×ˢ Y) ∩ (X' ×ˢ Y') := by
    rintro ⟨a, b⟩ ⟨⟨haX, haX'⟩, ⟨hbY, hbY'⟩⟩
    have h_first : (a, b) ∈ X ×ˢ Y := ⟨haX, hbY⟩
    have h_second : (a, b) ∈ X' ×ˢ Y' := ⟨haX', hbY'⟩
    exact ⟨h_first, h_second⟩
  -- Milestone 3: Mutual subset inclusion establishes set equality.
  exact Set.Subset.antisymm h_fwd h_rev

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy of
`distributivity_of_cartesian_products_over_intersections` using concrete distinct overlapping sets
in `ℕ`.
-/
lemma distributivity_of_cartesian_products_over_intersections_witness :
    ∃ (X X' Y Y' : Set ℕ),
      X ≠ X' ∧
      Y ≠ Y' ∧
      ((X ×ˢ Y) ∩ (X' ×ˢ Y')).Nonempty ∧
      (X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y') := by
  refine ⟨{0, 1}, {1, 2}, {3, 4}, {4, 5}, ?_, ?_, ?_,
    distributivity_of_cartesian_products_over_intersections {0, 1} {1, 2} {3, 4} {4, 5}⟩
  · intro h_eq
    have h0 : (0 : ℕ) ∈ ({1, 2} : Set ℕ) := by
      rw [← h_eq]
      exact Set.mem_insert 0 {1}
    rcases Set.mem_insert_iff.mp h0 with h01 | h02
    · exact Nat.zero_ne_one h01
    · exact absurd (Set.mem_singleton_iff.mp h02) (by decide)
  · intro h_eq
    have h3 : (3 : ℕ) ∈ ({4, 5} : Set ℕ) := by
      rw [← h_eq]
      exact Set.mem_insert 3 {4}
    rcases Set.mem_insert_iff.mp h3 with h34 | h35
    · exact absurd h34 (by decide)
    · exact absurd (Set.mem_singleton_iff.mp h35) (by decide)
  · refine ⟨(1, 4), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    · exact Set.mem_insert_of_mem 3 (Set.mem_singleton 4)
    · exact Set.mem_insert 1 {2}
    · exact Set.mem_insert 4 {5}

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.distributivity_of_cartesian_products_over_intersections' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms distributivity_of_cartesian_products_over_intersections

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.distributivity_of_cartesian_products_over_intersections_witness' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms distributivity_of_cartesian_products_over_intersections_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3
