-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Basic

/-!
# Volume: Real Analysis 1 - Module 1
# Chapter: Chapter 2 - Naive Set Theory
# Target: Proposition 2: De Morgan's Law for the Complement of an Intersection
# Markdown Proof: [[Proof of de Morgan's Laws of Set Complements]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015,
  Chapter 1, Section 1.2 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: The relative complement `C_M(A)` is formalized canonically
  as `M \ A`. The Markdown statement assumes `A, B ⊆ M`, which are never invoked in the
  proof; omitting these redundant hypotheses strictly generalizes the identity and avoids
  unused-variable warnings. Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes De Morgan's second law for relative complements: the complement of an
intersection in an ambient set `M` equals the union of the individual complements in `M`.
-/
theorem de_morgans_law_complement_intersection
    {α : Type*}
    (M A B : Set α) :
    M \ (A ∩ B) = (M \ A) ∪ (M \ B) := by
  -- Apply the Principle of Extensionality via mutual inclusion.
  apply Set.Subset.antisymm
  · -- Forward inclusion: `M \ (A ∩ B) ⊆ (M \ A) ∪ (M \ B)`.
    intro x hx
    classical
    have h_in_M : x ∈ M := hx.1
    have h_not_inter : x ∉ A ∩ B := hx.2
    -- Apply classical De Morgan duality to `¬(x ∈ A ∧ x ∈ B)`.
    have h_not_A_or_not_B : x ∉ A ∨ x ∉ B := by
      by_cases hA : x ∈ A
      · right
        intro hB
        exact h_not_inter ⟨hA, hB⟩
      · left
        exact hA
    -- Distribute `x ∈ M` across the resulting disjunction.
    cases h_not_A_or_not_B with
    | inl h_not_A => exact Or.inl ⟨h_in_M, h_not_A⟩
    | inr h_not_B => exact Or.inr ⟨h_in_M, h_not_B⟩
  · -- Reverse inclusion: `(M \ A) ∪ (M \ B) ⊆ M \ (A ∩ B)`.
    intro x hx
    cases hx with
    | inl h_in_cA =>
      have h_in_M : x ∈ M := h_in_cA.1
      have h_not_A : x ∉ A := h_in_cA.2
      have h_not_inter : x ∉ A ∩ B := fun h_inter => h_not_A h_inter.1
      exact ⟨h_in_M, h_not_inter⟩
    | inr h_in_cB =>
      have h_in_M : x ∈ M := h_in_cB.1
      have h_not_B : x ∉ B := h_in_cB.2
      have h_not_inter : x ∉ A ∩ B := fun h_inter => h_not_B h_inter.2
      exact ⟨h_in_M, h_not_inter⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the ambient setting of `de_morgans_law_complement_intersection` is
inhabited by distinct non-empty subsets of a non-empty ambient set with non-empty
complement of their intersection.
-/
lemma de_morgans_law_complement_intersection_witness :
    ∃ (M A B : Set ℕ),
      A ⊆ M ∧
      B ⊆ M ∧
      A ≠ B ∧
      (M \ (A ∩ B)).Nonempty ∧
      M \ (A ∩ B) = (M \ A) ∪ (M \ B) := by
  refine ⟨{0, 1, 2}, {0, 1}, {1, 2}, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    cases hx with
    | inl h0 => exact Or.inl h0
    | inr h1 => exact Or.inr (Or.inl h1)
  · intro x hx
    cases hx with
    | inl h1 => exact Or.inr (Or.inl h1)
    | inr h2 => exact Or.inr (Or.inr h2)
  · intro h_eq
    have h0 : (0 : ℕ) ∈ ({1, 2} : Set ℕ) := h_eq ▸ Or.inl rfl
    cases h0 with
    | inl h01 => exact Nat.zero_ne_one h01
    | inr h02 => exact (by decide : (0 : ℕ) ≠ 2) h02
  · refine ⟨0, Or.inl rfl, ?_⟩
    intro h_inter
    cases h_inter.2 with
    | inl h01 => exact Nat.zero_ne_one h01
    | inr h02 => exact (by decide : (0 : ℕ) ≠ 2) h02
  · exact de_morgans_law_complement_intersection {0, 1, 2} {0, 1} {1, 2}

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.de_morgans_law_complement_intersection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms de_morgans_law_complement_intersection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.de_morgans_law_complement_intersection_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms de_morgans_law_complement_intersection_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2
