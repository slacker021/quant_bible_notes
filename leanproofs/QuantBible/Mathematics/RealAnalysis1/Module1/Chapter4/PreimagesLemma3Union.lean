-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Lemma 3: Union Preservation of Preimages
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
Establishes that preimages preserve set unions:
`f ⁻¹' (A' ∪ B') = f ⁻¹' A' ∪ f ⁻¹' B'`.
-/
theorem preimage_union
    {X Y : Type*}
    (f : X → Y)
    (A' B' : Set Y) :
    f ⁻¹' (A' ∪ B') = f ⁻¹' A' ∪ f ⁻¹' B' := by
  -- Milestone 1: Apply set extensionality for an arbitrary `x : X`.
  ext x
  -- Milestone 2: Chain reversible membership equivalences.
  calc
    x ∈ f ⁻¹' (A' ∪ B') ↔ f x ∈ A' ∪ B' := Iff.rfl
    _ ↔ f x ∈ A' ∨ f x ∈ B' := Iff.rfl
    _ ↔ x ∈ f ⁻¹' A' ∨ x ∈ f ⁻¹' B' := Iff.rfl
    _ ↔ x ∈ f ⁻¹' A' ∪ f ⁻¹' B' := Iff.rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `preimage_union` is realized by a non-constant mapping with a
non-empty preimage of the union.
-/
lemma preimage_union_witness :
    ∃ (f : Int → Int) (A' B' : Set Int),
      (f ⁻¹' (A' ∪ B')).Nonempty ∧
      f ⁻¹' (A' ∪ B') = f ⁻¹' A' ∪ f ⁻¹' B' ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  let A' : Set Int := {1}
  let B' : Set Int := {2}
  refine ⟨f, A', B', ⟨0, ?_⟩, preimage_union f A' B', 0, 1, by decide⟩
  exact Or.inl (Set.mem_singleton 1)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.preimage_union' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms preimage_union

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.preimage_union_witness' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms preimage_union_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
