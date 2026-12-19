-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Theorem 3: Intersection Preservation Implies Disjointness Preservation
# Markdown Proof: [[Proof of Equivalent Characterizations of Injectivity]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015,
  Chapter 1, Section 1.3 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes implication `(3) → (4)` of the equivalent characterizations of
injectivity: if `f '' (U ∩ V) = f '' U ∩ f '' V` for all `U, V : Set X`, then
`A ∩ B = ∅ → f '' A ∩ f '' B = ∅` for all `A, B : Set X`.
-/
theorem injectivity_equiv_theorem_3
    {X Y : Type*}
    (f : X → Y)
    (h_inter : ∀ U V : Set X, f '' (U ∩ V) = f '' U ∩ f '' V) :
    ∀ A B : Set X, A ∩ B = ∅ → f '' A ∩ f '' B = ∅ := by
  intro A B h_disj
  -- Milestone 1: Apply intersection preservation and substitute `A ∩ B = ∅`.
  calc
    f '' A ∩ f '' B = f '' (A ∩ B) := (h_inter A B).symm
    _ = f '' (∅ : Set X) := by rw [h_disj]
    _ = ∅ := Set.image_empty f

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premise of `injectivity_equiv_theorem_3` is satisfied by a
concrete non-constant mapping (`n ↦ n + 1` on `Int`).
-/
lemma injectivity_equiv_theorem_3_witness :
    ∃ (f : Int → Int),
      (∀ U V : Set Int, f '' (U ∩ V) = f '' U ∩ f '' V) ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  refine ⟨f, ?_, 0, 1, by decide⟩
  intro U V
  ext y
  constructor
  · intro hy
    obtain ⟨x, ⟨hxU, hxV⟩, hfx⟩ := hy
    exact ⟨⟨x, hxU, hfx⟩, ⟨x, hxV, hfx⟩⟩
  · intro hy
    obtain ⟨⟨x₁, hx₁U, hfx₁⟩, ⟨x₂, hx₂V, hfx₂⟩⟩ := hy
    have h_eq : x₁ = x₂ := by
      have h_f : f x₁ = f x₂ := hfx₁.trans hfx₂.symm
      dsimp [f] at h_f
      omega
    rw [← h_eq] at hx₂V
    exact ⟨x₁, ⟨hx₁U, hx₂V⟩, hfx₁⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_3

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_3_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_3_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
