import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Equivalent Characterizations of Injectivity: Theorem 1

Formalizes Theorem 1 from *Proof of Equivalent Characterizations of Injectivity*
(Real Analysis 1, Module 1, Chapter 4): if `f : X → Y` is injective, then
`f ⁻¹' (f '' A) = A` for every subset `A : Set X`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem1

/-- Expansion property of image-preimage composition: for any mapping `f : X → Y`
and any subset `A : Set X` (including `A = ∅` and `X = ∅`), `A ⊆ f ⁻¹' (f '' A)`. -/
theorem subset_preimage_image {X Y : Type*} (f : X → Y) (A : Set X) :
    A ⊆ f ⁻¹' (f '' A) := by
  intro a ha
  rw [Set.mem_preimage, Set.mem_image]
  exact ⟨a, ha, rfl⟩

/-- Theorem 1 (`(1) => (2)`): if `f : X → Y` is injective, then for every subset
`A : Set X`, the preimage of the direct image equals `A`, i.e. `f ⁻¹' (f '' A) = A`.
Boundary cases `A = ∅`, `X = ∅`, and `f ⁻¹' (f '' A) = ∅` hold vacuously. -/
theorem preimage_image_eq_of_injective {X Y : Type*} (f : X → Y) :
    Function.Injective f → ∀ A : Set X, f ⁻¹' (f '' A) = A := by
  intro hf A
  have h_sub : A ⊆ f ⁻¹' (f '' A) := subset_preimage_image f A
  have h_sup : f ⁻¹' (f '' A) ⊆ A := by
    intro x hx
    rw [Set.mem_preimage, Set.mem_image] at hx
    obtain ⟨a, ha, hfa⟩ := hx
    have hfxa : f x = f a := hfa.symm
    have hxa : x = a := hf hfxa
    rw [hxa]
    exact ha
  exact Set.Subset.antisymm h_sup h_sub

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem1
