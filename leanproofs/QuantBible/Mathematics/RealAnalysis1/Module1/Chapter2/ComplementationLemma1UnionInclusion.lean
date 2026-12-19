-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Basic

/-!
# Volume: Real Analysis 1 - Module 1
# Chapter: Chapter 2 - Naive Set Theory
# Target: Lemma 1: Union Inclusion Characterization
# Markdown Proof: [[Proof of Elementary Lemma of Set Complementation]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015,
  Chapter 1, Section 1.2 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The ambient set `M` is modeled by the arbitrary type `α`, so `A, B, S : Set α` are
  subsets of the ambient universe. Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that two sets `A` and `B` are simultaneously subsets of `S` if and only if
their union `A ∪ B` is a subset of `S`.
-/
theorem complementation_lemma1_union_inclusion
    {α : Type*}
    (A B S : Set α) :
    (A ⊆ S ∧ B ⊆ S) ↔ A ∪ B ⊆ S := by
  constructor
  · -- Forward direction: `(A ⊆ S ∧ B ⊆ S) → A ∪ B ⊆ S`.
    intro h_both x hx
    have h_AS : A ⊆ S := h_both.1
    have h_BS : B ⊆ S := h_both.2
    cases hx with
    | inl hA => exact h_AS hA
    | inr hB => exact h_BS hB
  · -- Reverse direction: `A ∪ B ⊆ S → (A ⊆ S ∧ B ⊆ S)`.
    intro h_union
    have h_AS : A ⊆ S := by
      intro x hx
      have h_in_union : x ∈ A ∪ B := Or.inl hx
      exact h_union h_in_union
    have h_BS : B ⊆ S := by
      intro y hy
      have h_in_union : y ∈ A ∪ B := Or.inr hy
      exact h_union h_in_union
    exact ⟨h_AS, h_BS⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the ambient setting of `complementation_lemma1_union_inclusion` is
inhabited by distinct non-empty subsets of a non-empty superset `S`.
-/
lemma complementation_lemma1_union_inclusion_witness :
    ∃ (A B S : Set ℕ),
      A ≠ B ∧
      A.Nonempty ∧
      B.Nonempty ∧
      A ∪ B ⊆ S ∧
      ((A ⊆ S ∧ B ⊆ S) ↔ A ∪ B ⊆ S) := by
  refine ⟨{0}, {1}, {0, 1, 2}, ?_, ⟨0, rfl⟩, ⟨1, rfl⟩, ?_, ?_⟩
  · intro h_eq
    have h0 : (0 : ℕ) ∈ ({1} : Set ℕ) := h_eq ▸ (rfl : (0 : ℕ) ∈ ({0} : Set ℕ))
    exact Nat.zero_ne_one h0
  · intro x hx
    cases hx with
    | inl h0 => exact Or.inl h0
    | inr h1 => exact Or.inr (Or.inl h1)
  · exact complementation_lemma1_union_inclusion {0} {1} {0, 1, 2}

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.complementation_lemma1_union_inclusion' does not depend on any axioms
-/
#guard_msgs in
#print axioms complementation_lemma1_union_inclusion

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.complementation_lemma1_union_inclusion_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms complementation_lemma1_union_inclusion_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2
