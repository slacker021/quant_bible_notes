-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCompProp1Expansion

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Theorem 1: Injectivity Implies Left-Inverse Image-Preimage Identity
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
Establishes implication `(1) → (2)` of the equivalent characterizations of
injectivity: if `f` is injective, then `f ⁻¹' (f '' A) = A` for all `A : Set X`.
-/
theorem injectivity_equiv_theorem_1
    {X Y : Type*}
    (f : X → Y)
    (h_inj : Function.Injective f) :
    ∀ A : Set X, f ⁻¹' (f '' A) = A := by
  intro A
  -- Milestone 1: The expansion inclusion `A ⊆ f ⁻¹' (f '' A)` holds unconditionally.
  have h_exp : A ⊆ f ⁻¹' (f '' A) := image_preimage_expansion f A
  -- Milestone 2: Establish the reverse inclusion `f ⁻¹' (f '' A) ⊆ A` via injectivity.
  have h_rev : f ⁻¹' (f '' A) ⊆ A := by
    intro x hx
    obtain ⟨a, haA, hfa⟩ := hx
    have h_eq : a = x := h_inj hfa
    rw [← h_eq]
    exact haA
  -- Milestone 3: Conclude equality by antisymmetry of subset inclusion.
  exact Set.Subset.antisymm h_rev h_exp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premise of `injectivity_equiv_theorem_1` is satisfied by a
concrete non-constant injection (`n ↦ n + 1` on `Int`).
-/
lemma injectivity_equiv_theorem_1_witness :
    ∃ (f : Int → Int),
      Function.Injective f ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  refine ⟨f, ?_, 0, 1, by decide⟩
  intro x₁ x₂ h_eq
  dsimp [f] at h_eq
  omega

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_1' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_1

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_1_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
