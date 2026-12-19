-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Proposition 1: Expansion Bound of Image-Preimage Composition
# Markdown Proof: [[Proof of Composition of Image and Preimage Operators]]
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
Establishes the expansion bound for image-preimage composition:
`A ⊆ f ⁻¹' (f '' A)` for any mapping `f : X → Y` and subset `A : Set X`.
-/
theorem image_preimage_expansion
    {X Y : Type*}
    (f : X → Y)
    (A : Set X) :
    A ⊆ f ⁻¹' (f '' A) := by
  -- Milestone 1: Take an arbitrary element `x ∈ A`.
  intro x hxA
  -- Milestone 2: Certify that `f x ∈ f '' A` by definition of direct image.
  have h_fx_mem : f x ∈ f '' A := ⟨x, hxA, rfl⟩
  -- Milestone 3: Conclude `x ∈ f ⁻¹' (f '' A)` by definition of preimage.
  exact h_fx_mem

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `image_preimage_expansion` is realized by a non-constant mapping
and a non-empty subset.
-/
lemma image_preimage_expansion_witness :
    ∃ (f : Int → Int) (A : Set Int),
      A.Nonempty ∧
      A ⊆ f ⁻¹' (f '' A) ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n * n
  let A : Set Int := {1}
  refine ⟨f, A, ⟨1, Set.mem_singleton 1⟩, image_preimage_expansion f A, 0, 1, by decide⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.image_preimage_expansion' does not depend on any axioms
-/
#guard_msgs in
#print axioms image_preimage_expansion

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.image_preimage_expansion_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms image_preimage_expansion_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
