-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Basic

/-!
# Volume: Real Analysis 1 - Module 1
# Chapter: Chapter 2 - Naive Set Theory
# Target: Proposition 1: Distributive Law of Intersection over Union
# Markdown Proof: [[Proof of the Distributive Laws of Intersection and Union]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015,
  Chapter 1, Section 1.2 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the distributive law of set intersection over set union:
`A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)`.
-/
theorem distributive_law_inter_over_union
    {α : Type*}
    (A B C : Set α) :
    A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  -- Apply the Principle of Extensionality via mutual inclusion.
  apply Set.Subset.antisymm
  · -- Forward inclusion: `A ∩ (B ∪ C) ⊆ (A ∩ B) ∪ (A ∩ C)`.
    intro x hx
    have h_in_A : x ∈ A := hx.1
    have h_in_BC : x ∈ B ∪ C := hx.2
    cases h_in_BC with
    | inl h_in_B =>
      have h_in_AB : x ∈ A ∩ B := ⟨h_in_A, h_in_B⟩
      exact Or.inl h_in_AB
    | inr h_in_C =>
      have h_in_AC : x ∈ A ∩ C := ⟨h_in_A, h_in_C⟩
      exact Or.inr h_in_AC
  · -- Reverse inclusion: `(A ∩ B) ∪ (A ∩ C) ⊆ A ∩ (B ∪ C)`.
    intro x hx
    cases hx with
    | inl h_in_AB =>
      have h_in_A : x ∈ A := h_in_AB.1
      have h_in_BC : x ∈ B ∪ C := Or.inl h_in_AB.2
      exact ⟨h_in_A, h_in_BC⟩
    | inr h_in_AC =>
      have h_in_A : x ∈ A := h_in_AC.1
      have h_in_BC : x ∈ B ∪ C := Or.inr h_in_AC.2
      exact ⟨h_in_A, h_in_BC⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the ambient setting of `distributive_law_inter_over_union` is inhabited
by pairwise distinct sets yielding a non-empty intersection with the union.
-/
lemma distributive_law_inter_over_union_witness :
    ∃ (A B C : Set ℕ),
      A ≠ B ∧
      B ≠ C ∧
      (A ∩ (B ∪ C)).Nonempty ∧
      A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := by
  refine ⟨{0, 1}, {0}, {1}, ?_, ?_, ?_, ?_⟩
  · intro h_eq
    have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := h_eq ▸ Or.inr rfl
    exact (by decide : (1 : ℕ) ≠ 0) h1
  · intro h_eq
    have h0 : (0 : ℕ) ∈ ({1} : Set ℕ) := h_eq ▸ (rfl : (0 : ℕ) ∈ ({0} : Set ℕ))
    exact Nat.zero_ne_one h0
  · exact ⟨0, Or.inl rfl, Or.inl rfl⟩
  · exact distributive_law_inter_over_union {0, 1} {0} {1}

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.distributive_law_inter_over_union' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms distributive_law_inter_over_union

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.distributive_law_inter_over_union_witness' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms distributive_law_inter_over_union_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2
