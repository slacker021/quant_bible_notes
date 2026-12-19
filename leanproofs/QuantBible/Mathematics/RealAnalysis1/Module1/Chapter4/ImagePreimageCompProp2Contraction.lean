-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Proposition 2: Contraction Bound of Image-Preimage Composition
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
Establishes the contraction bound for image-preimage composition:
`f '' (f ⁻¹' B') ⊆ B'` for any mapping `f : X → Y` and subset `B' : Set Y`.
-/
theorem image_preimage_contraction
    {X Y : Type*}
    (f : X → Y)
    (B' : Set Y) :
    f '' (f ⁻¹' B') ⊆ B' := by
  -- Milestone 1: Unpack an arbitrary `y ∈ f '' (f ⁻¹' B')` via `x ∈ f ⁻¹' B'` with `f x = y`.
  intro y hy
  obtain ⟨x, hx_pre, hfx⟩ := hy
  -- Milestone 2: Unpack `x ∈ f ⁻¹' B'` as `f x ∈ B'`.
  have h_fxB : f x ∈ B' := hx_pre
  -- Milestone 3: Substitute `f x = y` to conclude `y ∈ B'`.
  rw [← hfx]
  exact h_fxB

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `image_preimage_contraction` is realized by a non-constant mapping
and a subset with a non-empty image-preimage composition.
-/
lemma image_preimage_contraction_witness :
    ∃ (f : Int → Int) (B' : Set Int),
      (f '' (f ⁻¹' B')).Nonempty ∧
      f '' (f ⁻¹' B') ⊆ B' ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  let B' : Set Int := {1}
  refine ⟨f, B', ⟨1, 0, Set.mem_singleton 1, rfl⟩, image_preimage_contraction f B', 0, 1, by decide⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.image_preimage_contraction' does not depend on any axioms
-/
#guard_msgs in
#print axioms image_preimage_contraction

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.image_preimage_contraction_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms image_preimage_contraction_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
