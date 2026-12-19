-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp3IntersectionSubdistributivity

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Theorem 2: Preimage-Image Identity Implies Intersection Preservation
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
Establishes implication `(2) → (3)` of the equivalent characterizations of
injectivity: if `f ⁻¹' (f '' S) = S` for all `S : Set X`, then
`f '' (A ∩ B) = f '' A ∩ f '' B` for all `A, B : Set X`.
-/
theorem injectivity_equiv_theorem_2
    {X Y : Type*}
    (f : X → Y)
    (h_pre_img : ∀ S : Set X, f ⁻¹' (f '' S) = S) :
    ∀ A B : Set X, f '' (A ∩ B) = f '' A ∩ f '' B := by
  intro A B
  -- Milestone 1: Forward inclusion holds unconditionally by intersection sub-distributivity.
  have h_fwd : f '' (A ∩ B) ⊆ f '' A ∩ f '' B :=
    direct_image_intersection_subdistributivity f A B
  -- Milestone 2: Establish the reverse inclusion `f '' A ∩ f '' B ⊆ f '' (A ∩ B)`.
  have h_rev : f '' A ∩ f '' B ⊆ f '' (A ∩ B) := by
    intro y hy
    obtain ⟨hyA, hyB⟩ := hy
    obtain ⟨x, hxA, hfx⟩ := hyA
    have hx_pre_B : x ∈ f ⁻¹' (f '' B) := by
      change f x ∈ f '' B
      rw [hfx]
      exact hyB
    have hxB : x ∈ B := by
      rw [h_pre_img B] at hx_pre_B
      exact hx_pre_B
    exact ⟨x, ⟨hxA, hxB⟩, hfx⟩
  -- Milestone 3: Conclude equality by antisymmetry of subset inclusion.
  exact Set.Subset.antisymm h_fwd h_rev

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premise of `injectivity_equiv_theorem_2` is satisfied by a
concrete non-constant mapping (`n ↦ n + 1` on `Int`).
-/
lemma injectivity_equiv_theorem_2_witness :
    ∃ (f : Int → Int),
      (∀ S : Set Int, f ⁻¹' (f '' S) = S) ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  refine ⟨f, ?_, 0, 1, by decide⟩
  intro S
  ext x
  constructor
  · intro hx
    obtain ⟨a, haS, hfa⟩ := hx
    have h_eq : a = x := by
      dsimp [f] at hfa
      omega
    rw [← h_eq]
    exact haS
  · intro hxS
    exact ⟨x, hxS, rfl⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_2' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_2

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_2_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
