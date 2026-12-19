-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Proposition 2: Non-Emptiness Preservation of the Direct Image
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
Establishes non-emptiness preservation of the direct image: if `A ≠ ∅`, then
`f '' A ≠ ∅`.
-/
theorem direct_image_nonemptiness
    {X Y : Type*}
    (f : X → Y)
    (A : Set X)
    (h_ne : A ≠ ∅) :
    f '' A ≠ ∅ := by
  -- Milestone 1: Extract a witness element `x₀ ∈ A` from `A ≠ ∅`.
  have h_nonempty : A.Nonempty := Set.ne_empty_iff_nonempty.mp h_ne
  obtain ⟨x₀, hx₀⟩ := h_nonempty
  -- Milestone 2: Certify that `f x₀` belongs to `f '' A`.
  have h_img_mem : f x₀ ∈ f '' A := ⟨x₀, hx₀, rfl⟩
  -- Milestone 3: Conclude `f '' A ≠ ∅` from the witness `f x₀ ∈ f '' A`.
  exact Set.ne_empty_iff_nonempty.mpr ⟨f x₀, h_img_mem⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `direct_image_nonemptiness` are jointly satisfiable
by a non-constant mapping and a non-empty subset.
-/
lemma direct_image_nonemptiness_witness :
    ∃ (f : Int → Int) (A : Set Int),
      A ≠ ∅ ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  let A : Set Int := {0}
  refine ⟨f, A, ?_, 0, 1, by decide⟩
  exact Set.ne_empty_iff_nonempty.mpr (Set.singleton_nonempty 0)

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.direct_image_nonemptiness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_image_nonemptiness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.direct_image_nonemptiness_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_image_nonemptiness_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
