-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Basic

/-!
# Volume: Real Analysis 1 - Module 1
# Chapter: Chapter 2 - Naive Set Theory
# Target: Proposition 2: Distributive Law of Union over Intersection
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
Establishes the distributive law of set union over set intersection:
`A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`.
-/
theorem distributive_law_union_over_inter
    {α : Type*}
    (A B C : Set α) :
    A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  -- Apply the Principle of Extensionality via mutual inclusion.
  apply Set.Subset.antisymm
  · -- Forward inclusion: `A ∪ (B ∩ C) ⊆ (A ∪ B) ∩ (A ∪ C)`.
    intro x hx
    cases hx with
    | inl h_in_A =>
      have h_in_AB : x ∈ A ∪ B := Or.inl h_in_A
      have h_in_AC : x ∈ A ∪ C := Or.inl h_in_A
      exact ⟨h_in_AB, h_in_AC⟩
    | inr h_in_BC =>
      have h_in_AB : x ∈ A ∪ B := Or.inr h_in_BC.1
      have h_in_AC : x ∈ A ∪ C := Or.inr h_in_BC.2
      exact ⟨h_in_AB, h_in_AC⟩
  · -- Reverse inclusion: `(A ∪ B) ∩ (A ∪ C) ⊆ A ∪ (B ∩ C)`.
    intro x hx
    classical
    have h_in_AB : x ∈ A ∪ B := hx.1
    have h_in_AC : x ∈ A ∪ C := hx.2
    -- Apply the law of excluded middle to `x ∈ A`.
    by_cases h_in_A : x ∈ A
    · exact Or.inl h_in_A
    · have h_in_B : x ∈ B := by
        cases h_in_AB with
        | inl hA => exact False.elim (h_in_A hA)
        | inr hB => exact hB
      have h_in_C : x ∈ C := by
        cases h_in_AC with
        | inl hA => exact False.elim (h_in_A hA)
        | inr hC => exact hC
      exact Or.inr ⟨h_in_B, h_in_C⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the ambient setting of `distributive_law_union_over_inter` is inhabited
by pairwise distinct sets yielding a non-empty union with the intersection.
-/
lemma distributive_law_union_over_inter_witness :
    ∃ (A B C : Set ℕ),
      A ≠ B ∧
      B ≠ C ∧
      (A ∪ (B ∩ C)).Nonempty ∧
      A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C) := by
  refine ⟨{0}, {1, 2}, {2, 3}, ?_, ?_, ?_, ?_⟩
  · intro h_eq
    have h0 : (0 : ℕ) ∈ ({1, 2} : Set ℕ) := h_eq ▸ (rfl : (0 : ℕ) ∈ ({0} : Set ℕ))
    cases h0 with
    | inl h01 => exact Nat.zero_ne_one h01
    | inr h02 => exact (by decide : (0 : ℕ) ≠ 2) h02
  · intro h_eq
    have h1 : (1 : ℕ) ∈ ({2, 3} : Set ℕ) := h_eq ▸ Or.inl rfl
    cases h1 with
    | inl h12 => exact (by decide : (1 : ℕ) ≠ 2) h12
    | inr h13 => exact (by decide : (1 : ℕ) ≠ 3) h13
  · exact ⟨0, Or.inl rfl⟩
  · exact distributive_law_union_over_inter {0} {1, 2} {2, 3}

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.distributive_law_union_over_inter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distributive_law_union_over_inter

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.distributive_law_union_over_inter_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distributive_law_union_over_inter_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2
