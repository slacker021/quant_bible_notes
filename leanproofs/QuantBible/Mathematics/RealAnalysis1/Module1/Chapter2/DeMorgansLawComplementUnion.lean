-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Basic

/-!
# Volume: Real Analysis 1 - Module 1
# Chapter: Chapter 2 - Naive Set Theory
# Target: Proposition 1: De Morgan's Law for the Complement of a Union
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
Establishes De Morgan's first law for relative complements: the complement of a union
in an ambient set `M` equals the intersection of the individual complements in `M`.
-/
theorem de_morgans_law_complement_union
    {α : Type*}
    (M A B : Set α) :
    M \ (A ∪ B) = (M \ A) ∩ (M \ B) := by
  -- Apply the Principle of Extensionality via mutual inclusion.
  apply Set.Subset.antisymm
  · -- Forward inclusion: `M \ (A ∪ B) ⊆ (M \ A) ∩ (M \ B)`.
    intro x hx
    have h_in_M : x ∈ M := hx.1
    have h_not_union : x ∉ A ∪ B := hx.2
    have h_not_A : x ∉ A := fun hA => h_not_union (Or.inl hA)
    have h_not_B : x ∉ B := fun hB => h_not_union (Or.inr hB)
    have h_in_cA : x ∈ M \ A := ⟨h_in_M, h_not_A⟩
    have h_in_cB : x ∈ M \ B := ⟨h_in_M, h_not_B⟩
    exact ⟨h_in_cA, h_in_cB⟩
  · -- Reverse inclusion: `(M \ A) ∩ (M \ B) ⊆ M \ (A ∪ B)`.
    intro x hx
    have h_in_cA : x ∈ M \ A := hx.1
    have h_in_cB : x ∈ M \ B := hx.2
    have h_in_M : x ∈ M := h_in_cA.1
    have h_not_A : x ∉ A := h_in_cA.2
    have h_not_B : x ∉ B := h_in_cB.2
    have h_not_union : x ∉ A ∪ B := by
      intro h_union
      cases h_union with
      | inl hA => exact h_not_A hA
      | inr hB => exact h_not_B hB
    exact ⟨h_in_M, h_not_union⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the ambient setting of `de_morgans_law_complement_union` is inhabited by
distinct non-empty subsets of a non-empty ambient set with non-empty complement.
-/
lemma de_morgans_law_complement_union_witness :
    ∃ (M A B : Set ℕ),
      A ⊆ M ∧
      B ⊆ M ∧
      A ≠ B ∧
      (M \ (A ∪ B)).Nonempty ∧
      M \ (A ∪ B) = (M \ A) ∩ (M \ B) := by
  refine ⟨{0, 1, 2}, {0}, {1}, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact Or.inl hx
  · intro x hx
    exact Or.inr (Or.inl hx)
  · intro h_eq
    have h0 : (0 : ℕ) ∈ ({1} : Set ℕ) := h_eq ▸ (rfl : (0 : ℕ) ∈ ({0} : Set ℕ))
    exact Nat.zero_ne_one h0
  · refine ⟨2, Or.inr (Or.inr rfl), ?_⟩
    intro h_mem
    cases h_mem with
    | inl h20 => exact (by decide : (2 : ℕ) ≠ 0) h20
    | inr h21 => exact (by decide : (2 : ℕ) ≠ 1) h21
  · exact de_morgans_law_complement_union {0, 1, 2} {0} {1}

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.de_morgans_law_complement_union' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms de_morgans_law_complement_union

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.de_morgans_law_complement_union_witness' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms de_morgans_law_complement_union_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2
