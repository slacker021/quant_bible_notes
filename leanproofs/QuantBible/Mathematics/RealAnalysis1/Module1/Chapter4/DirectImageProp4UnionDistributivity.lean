-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp1Monotonicity

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Proposition 4: Union Distributivity of the Direct Image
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
Establishes union distributivity of the direct image:
`f '' (A ∪ B) = f '' A ∪ f '' B`.
-/
theorem direct_image_union_distributivity
    {X Y : Type*}
    (f : X → Y)
    (A B : Set X) :
    f '' (A ∪ B) = f '' A ∪ f '' B := by
  -- Milestone 1: Forward inclusion `f '' (A ∪ B) ⊆ f '' A ∪ f '' B`.
  have h_fwd : f '' (A ∪ B) ⊆ f '' A ∪ f '' B := by
    intro y hy
    obtain ⟨x, hxAB, hfx⟩ := hy
    cases hxAB with
    | inl hxA => exact Or.inl ⟨x, hxA, hfx⟩
    | inr hxB => exact Or.inr ⟨x, hxB, hfx⟩
  -- Milestone 2: Reverse inclusion `f '' A ∪ f '' B ⊆ f '' (A ∪ B)` via monotonicity.
  have h_sub_A : f '' A ⊆ f '' (A ∪ B) :=
    direct_image_monotonicity f A (A ∪ B) Set.subset_union_left
  have h_sub_B : f '' B ⊆ f '' (A ∪ B) :=
    direct_image_monotonicity f B (A ∪ B) Set.subset_union_right
  have h_rev : f '' A ∪ f '' B ⊆ f '' (A ∪ B) :=
    Set.union_subset h_sub_A h_sub_B
  -- Milestone 3: Combine mutual inclusions via extensionality.
  exact Set.Subset.antisymm h_fwd h_rev

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `direct_image_union_distributivity` is realized by a non-constant
mapping on two distinct non-empty subsets.
-/
lemma direct_image_union_distributivity_witness :
    ∃ (f : Int → Int) (A B : Set Int),
      A.Nonempty ∧
      B.Nonempty ∧
      f '' (A ∪ B) = f '' A ∪ f '' B ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  let A : Set Int := {0}
  let B : Set Int := {1}
  refine ⟨f, A, B, ⟨0, Set.mem_singleton 0⟩, ⟨1, Set.mem_singleton 1⟩,
    direct_image_union_distributivity f A B, 0, 1, by decide⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.direct_image_union_distributivity' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_image_union_distributivity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.direct_image_union_distributivity_witness' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_image_union_distributivity_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
