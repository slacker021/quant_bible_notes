-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Lemma 2: Intersection Preservation of Preimages
# Markdown Proof: [[Proof of Fundamental Boolean Properties of Preimages]]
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
Establishes that preimages preserve set intersections:
`f ⁻¹' (A' ∩ B') = f ⁻¹' A' ∩ f ⁻¹' B'`.
-/
theorem preimage_intersection
    {X Y : Type*}
    (f : X → Y)
    (A' B' : Set Y) :
    f ⁻¹' (A' ∩ B') = f ⁻¹' A' ∩ f ⁻¹' B' := by
  -- Milestone 1: Apply set extensionality for an arbitrary `x : X`.
  ext x
  -- Milestone 2: Chain reversible membership equivalences.
  calc
    x ∈ f ⁻¹' (A' ∩ B') ↔ f x ∈ A' ∩ B' := Iff.rfl
    _ ↔ f x ∈ A' ∧ f x ∈ B' := Iff.rfl
    _ ↔ x ∈ f ⁻¹' A' ∧ x ∈ f ⁻¹' B' := Iff.rfl
    _ ↔ x ∈ f ⁻¹' A' ∩ f ⁻¹' B' := Iff.rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `preimage_intersection` is realized by a non-constant mapping
with a non-empty preimage of the intersection.
-/
lemma preimage_intersection_witness :
    ∃ (f : Int → Int) (A' B' : Set Int),
      (f ⁻¹' (A' ∩ B')).Nonempty ∧
      f ⁻¹' (A' ∩ B') = f ⁻¹' A' ∩ f ⁻¹' B' ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  let A' : Set Int := {1, 2}
  let B' : Set Int := {2, 3}
  refine ⟨f, A', B', ⟨1, ?_⟩, preimage_intersection f A' B', 0, 1, by decide⟩
  exact ⟨Or.inr (Set.mem_singleton 2), Or.inl rfl⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.preimage_intersection' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms preimage_intersection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.preimage_intersection_witness' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms preimage_intersection_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
