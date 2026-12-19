-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Basic

/-!
# Volume: Real Analysis 1 - Module 1
# Chapter: Chapter 2 - Naive Set Theory
# Target: Lemma 3: Double Complement Involution
# Markdown Proof: [[Proof of Elementary Lemma of Set Complementation]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015,
  Chapter 1, Section 1.2 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: The relative complement `C_M(A)` is formalized canonically
  as `M \ A`. Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that taking the relative complement twice in an ambient set `M` recovers
any subset `A ⊆ M`: `M \ (M \ A) = A`.
-/
theorem complementation_lemma3_double_complement
    {α : Type*}
    (M A : Set α)
    (hA : A ⊆ M) :
    M \ (M \ A) = A := by
  -- Apply the Principle of Extensionality via mutual inclusion.
  apply Set.Subset.antisymm
  · -- Forward inclusion: `M \ (M \ A) ⊆ A`.
    intro x hx
    classical
    have h_in_M : x ∈ M := hx.1
    have h_not_cA : x ∉ M \ A := hx.2
    -- Establish `x ∈ A` by contradiction using `x ∈ M`.
    by_contra h_not_A
    have h_in_cA : x ∈ M \ A := ⟨h_in_M, h_not_A⟩
    exact h_not_cA h_in_cA
  · -- Reverse inclusion: `A ⊆ M \ (M \ A)`.
    intro x h_in_A
    have h_in_M : x ∈ M := hA h_in_A
    have h_not_cA : x ∉ M \ A := fun h_in_cA => h_in_cA.2 h_in_A
    exact ⟨h_in_M, h_not_cA⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `complementation_lemma3_double_complement` are jointly
satisfiable by a proper non-empty subset `A` of a non-empty ambient set `M`.
-/
lemma complementation_lemma3_double_complement_witness :
    ∃ (M A : Set ℕ),
      A ⊆ M ∧
      A.Nonempty ∧
      (M \ A).Nonempty ∧
      M \ (M \ A) = A := by
  refine ⟨{0, 1}, {0}, ?_, ⟨0, rfl⟩, ?_, ?_⟩
  · intro x hx
    exact Or.inl hx
  · refine ⟨1, Or.inr rfl, ?_⟩
    intro h10
    exact (by decide : (1 : ℕ) ≠ 0) h10
  · exact complementation_lemma3_double_complement {0, 1} {0} (fun _ hx => Or.inl hx)

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.complementation_lemma3_double_complement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complementation_lemma3_double_complement

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.complementation_lemma3_double_complement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complementation_lemma3_double_complement_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2
