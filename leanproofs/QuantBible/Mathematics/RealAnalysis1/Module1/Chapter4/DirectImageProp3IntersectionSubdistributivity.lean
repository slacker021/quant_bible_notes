-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Proposition 3: Intersection Sub-Distributivity of the Direct Image
# Markdown Proof: [[Proof of Properties of the Direct Image]]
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
Establishes intersection sub-distributivity of the direct image:
`f '' (A ∩ B) ⊆ f '' A ∩ f '' B`.
-/
theorem direct_image_intersection_subdistributivity
    {X Y : Type*}
    (f : X → Y)
    (A B : Set X) :
    f '' (A ∩ B) ⊆ f '' A ∩ f '' B := by
  -- Milestone 1: Unpack an arbitrary `y ∈ f '' (A ∩ B)` via its preimage witness `x ∈ A ∩ B`.
  intro y hy
  obtain ⟨x, hxAB, hfx⟩ := hy
  -- Milestone 2: Decompose intersection membership `x ∈ A ∩ B` into `x ∈ A` and `x ∈ B`.
  obtain ⟨hxA, hxB⟩ := hxAB
  -- Milestone 3: Establish `y ∈ f '' A` and `y ∈ f '' B` individually.
  have hyA : y ∈ f '' A := ⟨x, hxA, hfx⟩
  have hyB : y ∈ f '' B := ⟨x, hxB, hfx⟩
  exact ⟨hyA, hyB⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `direct_image_intersection_subdistributivity` is realized by a
non-constant mapping on subsets with a non-empty intersection.
-/
lemma direct_image_intersection_subdistributivity_witness :
    ∃ (f : Int → Int) (A B : Set Int),
      (A ∩ B).Nonempty ∧
      f '' (A ∩ B) ⊆ f '' A ∩ f '' B ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  let A : Set Int := {0, 1}
  let B : Set Int := {1, 2}
  refine ⟨f, A, B, ⟨1, ?_, ?_⟩, direct_image_intersection_subdistributivity f A B, 0, 1, by decide⟩
  · exact Or.inr (Set.mem_singleton 1)
  · exact Or.inl rfl

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.direct_image_intersection_subdistributivity' does not depend on any axioms
-/
#guard_msgs in
#print axioms direct_image_intersection_subdistributivity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.direct_image_intersection_subdistributivity_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms direct_image_intersection_subdistributivity_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
