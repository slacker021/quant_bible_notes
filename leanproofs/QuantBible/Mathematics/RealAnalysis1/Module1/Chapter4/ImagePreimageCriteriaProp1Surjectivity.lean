-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCompProp2Contraction

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Proposition 1: Image-Preimage Criterion for Surjectivity
# Markdown Proof: [[Proof of Image-Preimage Criteria for Surjectivity and Bijectivity]]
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
Establishes that a mapping `f : X → Y` is surjective if and only if
`f '' (f ⁻¹' B') = B'` for every subset `B' : Set Y`.
-/
theorem surjectivity_image_preimage_criterion
    {X Y : Type*}
    (f : X → Y) :
    Function.Surjective f ↔ ∀ B' : Set Y, f '' (f ⁻¹' B') = B' := by
  constructor
  · -- Necessity
    intro h_surj B'
    -- Milestone 1: Forward inclusion holds unconditionally by contraction bound.
    have h_fwd : f '' (f ⁻¹' B') ⊆ B' := image_preimage_contraction f B'
    -- Milestone 2: Reverse inclusion `B' ⊆ f '' (f ⁻¹' B')` via surjectivity.
    have h_rev : B' ⊆ f '' (f ⁻¹' B') := by
      intro y hyB
      obtain ⟨x, hfx⟩ := h_surj y
      have hx_pre : x ∈ f ⁻¹' B' := by
        change f x ∈ B'
        rw [hfx]
        exact hyB
      exact ⟨x, hx_pre, hfx⟩
    exact Set.Subset.antisymm h_fwd h_rev
  · -- Sufficiency
    intro h_all y
    -- Milestone 3: Instantiate the criterion at `B' = Set.univ`.
    have h_univ : f '' (f ⁻¹' Set.univ) = Set.univ := h_all Set.univ
    have hy_mem : y ∈ f '' (f ⁻¹' Set.univ) := by
      rw [h_univ]
      exact Set.mem_univ y
    obtain ⟨x, _, hfx⟩ := hy_mem
    exact ⟨x, hfx⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `surjectivity_image_preimage_criterion` is realized by a concrete
non-constant surjection (`n ↦ n + 1` on `Int`).
-/
lemma surjectivity_image_preimage_criterion_witness :
    ∃ (f : Int → Int),
      Function.Surjective f ∧
      (∀ B' : Set Int, f '' (f ⁻¹' B') = B') ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  have h_surj : Function.Surjective f := by
    intro y
    refine ⟨y - 1, ?_⟩
    dsimp [f]
    omega
  refine ⟨f, h_surj, (surjectivity_image_preimage_criterion f).mp h_surj, 0, 1, by decide⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.surjectivity_image_preimage_criterion' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjectivity_image_preimage_criterion

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.surjectivity_image_preimage_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjectivity_image_preimage_criterion_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
