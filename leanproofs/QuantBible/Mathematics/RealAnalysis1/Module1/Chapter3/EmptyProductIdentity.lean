-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Set.Prod

/-!
# Volume: Mathematics - Real Analysis 1
# Chapter: Module 1 - Chapter 3 - Cartesian Products and Relations
# Target: Theorem: Empty Product Identity
# Markdown Proof: [[Proof of the Empty Product Identity]]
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
Establishes the Empty Product Identity: the Cartesian product `X ×ˢ Y` is empty if and only if
at least one of the factor sets `X` or `Y` is empty.
-/
theorem empty_product_identity
    {α β : Type*}
    (X : Set α)
    (Y : Set β) :
    X ×ˢ Y = ∅ ↔ X = ∅ ∨ Y = ∅ := by
  constructor
  · -- Necessity: prove via the contrapositive `¬ (X = ∅ ∨ Y = ∅) → X ×ˢ Y ≠ ∅`.
    intro h_prod_empty
    classical
    by_contra h_not_or
    have h_both_ne : X ≠ ∅ ∧ Y ≠ ∅ := not_or.mp h_not_or
    have hX_nonempty : X.Nonempty := Set.ne_empty_iff_nonempty.mp h_both_ne.1
    have hY_nonempty : Y.Nonempty := Set.ne_empty_iff_nonempty.mp h_both_ne.2
    rcases hX_nonempty with ⟨x₀, hx₀⟩
    rcases hY_nonempty with ⟨y₀, hy₀⟩
    have h_pair_mem : (x₀, y₀) ∈ X ×ˢ Y := ⟨hx₀, hy₀⟩
    have h_prod_ne : X ×ˢ Y ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨(x₀, y₀), h_pair_mem⟩
    exact h_prod_ne h_prod_empty
  · -- Sufficiency: proceed by contradiction assuming `X ×ˢ Y ≠ ∅`.
    intro h_or_empty
    classical
    by_contra h_prod_ne
    have h_prod_nonempty : (X ×ˢ Y).Nonempty := Set.ne_empty_iff_nonempty.mp h_prod_ne
    rcases h_prod_nonempty with ⟨⟨x₀, y₀⟩, hx₀, hy₀⟩
    have hX_ne : X ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨x₀, hx₀⟩
    have hY_ne : Y ≠ ∅ := Set.ne_empty_iff_nonempty.mpr ⟨y₀, hy₀⟩
    have h_not_or : ¬ (X = ∅ ∨ Y = ∅) := not_or.mpr ⟨hX_ne, hY_ne⟩
    exact h_not_or h_or_empty

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy of `empty_product_identity` with concrete sets in `ℕ`,
exhibiting both a non-empty product and an empty product with one non-empty factor.
-/
lemma empty_product_identity_witness :
    ∃ (X : Set ℕ) (Y : Set ℕ),
      X.Nonempty ∧
      Y.Nonempty ∧
      X ≠ Y ∧
      X ×ˢ Y ≠ ∅ ∧
      (∅ : Set ℕ) ×ˢ Y = ∅ := by
  refine ⟨{0}, {0, 1}, ⟨0, Set.mem_singleton 0⟩, ⟨0, Set.mem_insert 0 {1}⟩, ?_, ?_, ?_⟩
  · intro h_eq
    have h1 : (1 : ℕ) ∈ ({0} : Set ℕ) := by
      rw [h_eq]
      exact Set.mem_insert_of_mem 0 (Set.mem_singleton 1)
    exact Nat.one_ne_zero (Set.mem_singleton_iff.mp h1)
  · exact Set.ne_empty_iff_nonempty.mpr ⟨(0, 1), Set.mem_singleton 0,
      Set.mem_insert_of_mem 0 (Set.mem_singleton 1)⟩
  · exact (empty_product_identity (∅ : Set ℕ) ({0, 1} : Set ℕ)).mpr (Or.inl rfl)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.empty_product_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms empty_product_identity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.empty_product_identity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms empty_product_identity_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3
