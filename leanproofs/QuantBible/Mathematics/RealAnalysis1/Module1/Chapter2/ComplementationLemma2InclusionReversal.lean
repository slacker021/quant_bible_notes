-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Basic

/-!
# Volume: Real Analysis 1 - Module 1
# Chapter: Chapter 2 - Naive Set Theory
# Target: Lemma 2: Inclusion Reversal under Set Complementation
# Markdown Proof: [[Proof of Elementary Lemma of Set Complementation]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015,
  Chapter 1, Section 1.2 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: The relative complement `C_M(A)` is formalized canonically
  as `M \ A`. The hypothesis `hA : A ⊆ M` is load-bearing for sufficiency; the Markdown
  premise `B ⊆ M` is never invoked in the proof and is omitted to strictly generalize the
  result and avoid unused-variable warnings. Additional Lean-only technical typeclasses
  (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for any subset `A` of an ambient set `M` and any set `B`,
`A ⊆ B` holds if and only if the relative complements satisfy `M \ B ⊆ M \ A`.
-/
theorem complementation_lemma2_inclusion_reversal
    {α : Type*}
    (M A B : Set α)
    (hA : A ⊆ M) :
    A ⊆ B ↔ M \ B ⊆ M \ A := by
  constructor
  · -- Necessity: `A ⊆ B → M \ B ⊆ M \ A`.
    intro h_AB x hx
    have h_in_M : x ∈ M := hx.1
    have h_not_B : x ∉ B := hx.2
    -- Establish `x ∉ A` by contradiction.
    have h_not_A : x ∉ A := by
      intro h_in_A
      have h_in_B : x ∈ B := h_AB h_in_A
      exact h_not_B h_in_B
    exact ⟨h_in_M, h_not_A⟩
  · -- Sufficiency: `M \ B ⊆ M \ A → A ⊆ B`.
    intro h_comp x h_in_A
    classical
    have h_in_M : x ∈ M := hA h_in_A
    -- Establish `x ∈ B` by contradiction.
    by_contra h_not_B
    have h_in_cB : x ∈ M \ B := ⟨h_in_M, h_not_B⟩
    have h_in_cA : x ∈ M \ A := h_comp h_in_cB
    exact h_in_cA.2 h_in_A

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `complementation_lemma2_inclusion_reversal` are jointly
satisfiable by distinct non-empty subsets of a non-empty ambient set `M`.
-/
lemma complementation_lemma2_inclusion_reversal_witness :
    ∃ (M A B : Set ℕ),
      A ⊆ M ∧
      A ≠ B ∧
      A.Nonempty ∧
      (M \ B).Nonempty ∧
      (A ⊆ B ↔ M \ B ⊆ M \ A) := by
  refine ⟨{0, 1, 2}, {0}, {0, 1}, ?_, ?_, ⟨0, rfl⟩, ?_, ?_⟩
  · intro x hx
    exact Or.inl hx
  · intro h_eq
    have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := h_eq ▸ Or.inr rfl
    exact (by decide : (1 : ℕ) ≠ 0) h1
  · refine ⟨2, Or.inr (Or.inr rfl), ?_⟩
    intro h_mem
    cases h_mem with
    | inl h20 => exact (by decide : (2 : ℕ) ≠ 0) h20
    | inr h21 => exact (by decide : (2 : ℕ) ≠ 1) h21
  · exact complementation_lemma2_inclusion_reversal {0, 1, 2} {0} {0, 1}
      (fun _ hx => Or.inl hx)

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.complementation_lemma2_inclusion_reversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complementation_lemma2_inclusion_reversal

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2.complementation_lemma2_inclusion_reversal_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complementation_lemma2_inclusion_reversal_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter2
