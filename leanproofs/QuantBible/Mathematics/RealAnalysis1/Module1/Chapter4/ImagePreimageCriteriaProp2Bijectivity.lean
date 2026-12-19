-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCompProp1Expansion
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.ImagePreimageCriteriaProp1Surjectivity

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Proposition 2: Image-Preimage Criterion for Bijectivity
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
Establishes that a mapping `f : X → Y` is bijective if and only if
`f ⁻¹' (f '' A) = A` for all `A : Set X` and `f '' (f ⁻¹' B') = B'` for all `B' : Set Y`.
-/
theorem bijectivity_image_preimage_criterion
    {X Y : Type*}
    (f : X → Y) :
    Function.Bijective f ↔
      (∀ A : Set X, f ⁻¹' (f '' A) = A) ∧ (∀ B' : Set Y, f '' (f ⁻¹' B') = B') := by
  constructor
  · -- Necessity
    intro h_bij
    obtain ⟨h_inj, h_surj⟩ := h_bij
    constructor
    · -- Milestone 1: Establish `f ⁻¹' (f '' A) = A` from injectivity and expansion bound.
      intro A
      have h_exp : A ⊆ f ⁻¹' (f '' A) := image_preimage_expansion f A
      have h_rev : f ⁻¹' (f '' A) ⊆ A := by
        intro x hx
        obtain ⟨a, haA, hfa⟩ := hx
        have h_eq : a = x := h_inj hfa
        rw [← h_eq]
        exact haA
      exact Set.Subset.antisymm h_rev h_exp
    · -- Milestone 2: Establish `f '' (f ⁻¹' B') = B'` via the surjectivity criterion.
      exact (surjectivity_image_preimage_criterion f).mp h_surj
  · -- Sufficiency
    intro h_crit
    obtain ⟨h_pre_img, h_img_pre⟩ := h_crit
    constructor
    · -- Milestone 3: Establish injectivity by evaluating at singleton subsets `{x₁}`.
      intro x₁ x₂ h_fx
      have h_fx2_mem : f x₂ ∈ f '' ({x₁} : Set X) := ⟨x₁, Set.mem_singleton x₁, h_fx⟩
      have h_x2_pre : x₂ ∈ f ⁻¹' (f '' ({x₁} : Set X)) := h_fx2_mem
      rw [h_pre_img {x₁}] at h_x2_pre
      exact (Set.mem_singleton_iff.mp h_x2_pre).symm
    · -- Milestone 4: Establish surjectivity via the surjectivity criterion.
      exact (surjectivity_image_preimage_criterion f).mpr h_img_pre

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `bijectivity_image_preimage_criterion` is realized by a concrete
non-constant bijection (`n ↦ n + 1` on `Int`).
-/
lemma bijectivity_image_preimage_criterion_witness :
    ∃ (f : Int → Int),
      Function.Bijective f ∧
      (∀ A : Set Int, f ⁻¹' (f '' A) = A) ∧
      (∀ B' : Set Int, f '' (f ⁻¹' B') = B') ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  have h_bij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ h_eq
      dsimp [f] at h_eq
      omega
    · intro y
      refine ⟨y - 1, ?_⟩
      dsimp [f]
      omega
  have h_crit := (bijectivity_image_preimage_criterion f).mp h_bij
  exact ⟨f, h_bij, h_crit.1, h_crit.2, 0, 1, by decide⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.bijectivity_image_preimage_criterion' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijectivity_image_preimage_criterion

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.bijectivity_image_preimage_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bijectivity_image_preimage_criterion_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
