-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Proposition 1: Monotonicity of the Direct Image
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
Establishes monotonicity of the direct image: if `A ⊆ B`, then `f '' A ⊆ f '' B`.
-/
theorem direct_image_monotonicity
    {X Y : Type*}
    (f : X → Y)
    (A B : Set X)
    (h_sub : A ⊆ B) :
    f '' A ⊆ f '' B := by
  -- Milestone 1: Unpack an arbitrary element `y ∈ f '' A` via its preimage witness `x ∈ A`.
  intro y hy
  obtain ⟨x, hxA, hfx⟩ := hy
  -- Milestone 2: Transfer membership from `A` to `B` using `A ⊆ B`.
  have hxB : x ∈ B := h_sub hxA
  -- Milestone 3: Conclude `y ∈ f '' B` using `x ∈ B` and `f x = y`.
  exact ⟨x, hxB, hfx⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `direct_image_monotonicity` are jointly satisfiable
by a non-constant mapping and non-empty subsets with `A ⊂ B`.
-/
lemma direct_image_monotonicity_witness :
    ∃ (f : Int → Int) (A B : Set Int),
      A ⊆ B ∧
      A.Nonempty ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  let A : Set Int := {0}
  let B : Set Int := {0, 1}
  refine ⟨f, A, B, ?_, ?_, 0, 1, by decide⟩
  · intro x hx
    exact Or.inl hx
  · exact ⟨0, Set.mem_singleton 0⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.direct_image_monotonicity' does not depend on any axioms
-/
#guard_msgs in
#print axioms direct_image_monotonicity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.direct_image_monotonicity_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms direct_image_monotonicity_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
