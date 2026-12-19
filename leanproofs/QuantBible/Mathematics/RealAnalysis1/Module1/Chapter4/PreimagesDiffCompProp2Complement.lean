-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.PreimagesDiffCompProp1Difference

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Proposition 2: Preimage of a Set Complement
# Markdown Proof: [[Proof of Preimages of Differences and Complements]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015,
  Chapter 1, Section 1.3 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  using Lean's canonical relative complement `A'ᶜ` for `C_Y(A')` and `(f ⁻¹' A')ᶜ` for
  `C_X(f⁻¹(A'))`. Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that preimages preserve set complements:
`f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ`.
-/
theorem preimage_complement
    {X Y : Type*}
    (f : X → Y)
    (A' : Set Y) :
    f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ := by
  -- Milestone 1: Establish that the preimage of the total codomain equals the total domain.
  have h_univ : f ⁻¹' (Set.univ : Set Y) = (Set.univ : Set X) := by
    ext x
    exact Iff.rfl
  -- Milestone 2: Reduce complementation to set difference via `preimage_difference`.
  calc
    f ⁻¹' A'ᶜ = f ⁻¹' (Set.univ \ A') := by rw [Set.compl_eq_univ_sdiff]
    _ = f ⁻¹' Set.univ \ f ⁻¹' A' := preimage_difference f Set.univ A'
    _ = Set.univ \ f ⁻¹' A' := by rw [h_univ]
    _ = (f ⁻¹' A')ᶜ := by rw [Set.compl_eq_univ_sdiff]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `preimage_complement` is realized by a non-constant mapping with
a non-empty preimage of the complement.
-/
lemma preimage_complement_witness :
    ∃ (f : Int → Int) (A' : Set Int),
      (f ⁻¹' A'ᶜ).Nonempty ∧
      f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  let A' : Set Int := {1}
  refine ⟨f, A', ⟨1, ?_⟩, preimage_complement f A', 0, 1, by decide⟩
  change f 1 ∉ A'
  decide

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.preimage_complement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preimage_complement

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.preimage_complement_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preimage_complement_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
