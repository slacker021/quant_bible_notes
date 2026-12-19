-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Prod

/-!
# Volume: Mathematics - Real Analysis 1
# Chapter: Module 1 - Chapter 3 - Cartesian Products and Relations
# Target: Theorem: Inclusion of Cartesian Products
# Markdown Proof: [[Proof of the Inclusion of Cartesian Products]]
# Primary Source: Paul R. Halmos, *Naive Set Theory*, 1960, Section 6 (ISBN: 978-0-387-90092-6)
# Signature Fidelity Note: The Markdown chapter states `A, B, X, Y` are non-empty, whereas only
  `A.Nonempty` and `B.Nonempty` are used in the proof (when `X = ∅` or `Y = ∅`, both sides of
  the equivalence are false whenever `A` and `B` are non-empty). Omitting the unused premises
  `X.Nonempty` and `Y.Nonempty` preserves strict mathematical fidelity while satisfying
  `linter.unusedVariables`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Inclusion of Cartesian Products: for non-empty sets `A` and `B`,
`A ×ˢ B ⊆ X ×ˢ Y` holds if and only if `A ⊆ X` and `B ⊆ Y`.
-/
theorem inclusion_of_cartesian_products
    {α β : Type*}
    (A X : Set α)
    (B Y : Set β)
    (hA : A.Nonempty)
    (hB : B.Nonempty) :
    A ×ˢ B ⊆ X ×ˢ Y ↔ A ⊆ X ∧ B ⊆ Y := by
  constructor
  · -- Reverse Direction in Markdown: deduce `A ⊆ X` and `B ⊆ Y` from `A ×ˢ B ⊆ X ×ˢ Y`.
    intro h_prod_sub
    -- Milestone 1: Establish `A ⊆ X` using a witness `b₀ ∈ B`.
    have hAX : A ⊆ X := by
      intro a ha
      rcases hB with ⟨b₀, hb₀⟩
      have h_pair_AB : (a, b₀) ∈ A ×ˢ B := ⟨ha, hb₀⟩
      have h_pair_XY : (a, b₀) ∈ X ×ˢ Y := h_prod_sub h_pair_AB
      exact h_pair_XY.1
    -- Milestone 2: Establish `B ⊆ Y` using a witness `a₀ ∈ A`.
    have hBY : B ⊆ Y := by
      intro b hb
      rcases hA with ⟨a₀, ha₀⟩
      have h_pair_AB : (a₀, b) ∈ A ×ˢ B := ⟨ha₀, hb⟩
      have h_pair_XY : (a₀, b) ∈ X ×ˢ Y := h_prod_sub h_pair_AB
      exact h_pair_XY.2
    exact ⟨hAX, hBY⟩
  · -- Forward Direction in Markdown: deduce `A ×ˢ B ⊆ X ×ˢ Y` from `A ⊆ X ∧ B ⊆ Y`.
    rintro ⟨hAX, hBY⟩ ⟨a, b⟩ ⟨ha, hb⟩
    have haX : a ∈ X := hAX ha
    have hbY : b ∈ Y := hBY hb
    exact ⟨haX, hbY⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `inclusion_of_cartesian_products` are jointly satisfiable by
concrete non-empty sets in `ℕ` with strict inclusions `A ≠ X` and `B ≠ Y`.
-/
lemma inclusion_of_cartesian_products_witness :
    ∃ (A X B Y : Set ℕ),
      A.Nonempty ∧
      B.Nonempty ∧
      X.Nonempty ∧
      Y.Nonempty ∧
      A ⊆ X ∧
      B ⊆ Y ∧
      A ≠ X ∧
      B ≠ Y := by
  refine ⟨{0}, {0, 1}, {2}, {2, 3},
    ⟨0, Set.mem_singleton 0⟩,
    ⟨2, Set.mem_singleton 2⟩,
    ⟨0, Set.mem_insert 0 {1}⟩,
    ⟨2, Set.mem_insert 2 {3}⟩,
    ?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact Set.mem_insert 0 {1}
  · intro b hb
    rw [Set.mem_singleton_iff.mp hb]
    exact Set.mem_insert 2 {3}
  · intro h_eq
    have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := by
      rw [h_eq]
      exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    exact Nat.one_ne_zero (Set.mem_singleton_iff.mp h1)
  · intro h_eq
    have h3 : (3 : ℕ) ∈ ({2} : Set ℕ) := by
      rw [h_eq]
      exact Set.mem_insert_of_mem 2 (Set.mem_singleton 3)
    exact absurd (Set.mem_singleton_iff.mp h3) (by decide)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.inclusion_of_cartesian_products' does not depend on any axioms
-/
#guard_msgs in
#print axioms inclusion_of_cartesian_products

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.inclusion_of_cartesian_products_witness' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms inclusion_of_cartesian_products_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3
