import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Image-Preimage Criteria — Proposition 2 (Bijectivity Criterion)

Formalization of Proposition 2 from Chapter 4 (*Proof of Image-Preimage Criteria for
Surjectivity and Bijectivity*): a mapping `f : X → Y` is bijective if and only if
`f ⁻¹' (f '' A) = A` for all `A : Set X` and `f '' (f ⁻¹' B') = B'` for all `B' : Set Y`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4

namespace ImagePreimageCriteriaProp2Bijectivity

/-- Expansion bound: every subset `A ⊆ X` satisfies `A ⊆ f ⁻¹' (f '' A)`. -/
private theorem subset_preimage_image {X Y : Type*} (f : X → Y) (A : Set X) :
    A ⊆ f ⁻¹' (f '' A) := by
  intro x hx
  rw [Set.mem_preimage, Set.mem_image]
  exact ⟨x, hx, rfl⟩

/-- Surjectivity criterion: `f : X → Y` is surjective if and only if
`f '' (f ⁻¹' B') = B'` for every `B' : Set Y`. -/
private theorem surjective_iff_image_preimage {X Y : Type*} (f : X → Y) :
    Function.Surjective f ↔ ∀ B' : Set Y, f '' (f ⁻¹' B') = B' := by
  constructor
  · intro hsurj B'
    have hsub : f '' (f ⁻¹' B') ⊆ B' := by
      intro y hy
      rw [Set.mem_image] at hy
      rcases hy with ⟨x, hx, rfl⟩
      exact Set.mem_preimage.mp hx
    have hsup : B' ⊆ f '' (f ⁻¹' B') := by
      intro y hy
      rcases hsurj y with ⟨x, hfx⟩
      rw [Set.mem_image]
      have hx : x ∈ f ⁻¹' B' := by
        rw [Set.mem_preimage, hfx]
        exact hy
      exact ⟨x, hx, hfx⟩
    exact Set.Subset.antisymm hsub hsup
  · intro himg y
    have hy : y ∈ f '' (f ⁻¹' ({y} : Set Y)) := by
      rw [himg {y}]
      exact Set.mem_singleton_iff.mpr rfl
    rw [Set.mem_image] at hy
    rcases hy with ⟨x, _, hfx⟩
    exact ⟨x, hfx⟩

/-- Proposition 2 (Bijectivity Criterion): a mapping `f : X → Y` is bijective if and only if
`f ⁻¹' (f '' A) = A` for every `A : Set X` and `f '' (f ⁻¹' B') = B'` for every
`B' : Set Y`. -/
theorem bijective_iff_preimage_image_and_image_preimage {X Y : Type*} (f : X → Y) :
    Function.Bijective f ↔
      (∀ A : Set X, f ⁻¹' (f '' A) = A) ∧ (∀ B' : Set Y, f '' (f ⁻¹' B') = B') := by
  constructor
  · intro ⟨hinj, hsurj⟩
    have himg : ∀ B' : Set Y, f '' (f ⁻¹' B') = B' :=
      (surjective_iff_image_preimage f).mp hsurj
    have hpre : ∀ A : Set X, f ⁻¹' (f '' A) = A := by
      intro A
      have hsub : f ⁻¹' (f '' A) ⊆ A := by
        intro x hx
        have hfx : f x ∈ f '' A := Set.mem_preimage.mp hx
        rw [Set.mem_image] at hfx
        rcases hfx with ⟨a, ha, hfa⟩
        have hxa : x = a := hinj hfa.symm
        rw [hxa]
        exact ha
      exact Set.Subset.antisymm hsub (subset_preimage_image f A)
    exact ⟨hpre, himg⟩
  · intro ⟨hpre, himg⟩
    have hsurj : Function.Surjective f :=
      (surjective_iff_image_preimage f).mpr himg
    have hinj : Function.Injective f := by
      intro x₁ x₂ hf
      have hx₂_img : f x₂ ∈ f '' ({x₁} : Set X) := by
        rw [Set.mem_image]
        exact ⟨x₁, Set.mem_singleton_iff.mpr rfl, hf⟩
      have hx₂_pre : x₂ ∈ f ⁻¹' (f '' ({x₁} : Set X)) :=
        Set.mem_preimage.mpr hx₂_img
      rw [hpre {x₁}] at hx₂_pre
      exact (Set.mem_singleton_iff.mp hx₂_pre).symm
    exact ⟨hinj, hsurj⟩

end ImagePreimageCriteriaProp2Bijectivity

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
