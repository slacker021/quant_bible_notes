import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Composition of Image and Preimage Operators — Proposition 1 (Expansion Bound)

Formalization of Proposition 1 from
`Proof of Composition of Image and Preimage Operators.md` (Chapter 4).

For any mapping `f : X → Y` and any subset `A : Set X`, every element of `A` lies in the
preimage of the direct image of `A`, i.e., `A ⊆ f ⁻¹' (f '' A)`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
namespace ImagePreimageCompProp1Expansion

/-- Vacuous base case of Proposition 1: for `∅ : Set X` (in particular when `X` is empty),
`∅ ⊆ f ⁻¹' (f '' ∅)` holds because `∅` is a subset of every set. -/
theorem empty_subset_preimage_image {X Y : Type*} (f : X → Y) :
    (∅ : Set X) ⊆ f ⁻¹' (f '' (∅ : Set X)) := by
  intro x hx
  simp only [Set.mem_empty_iff_false] at hx

/-- **Proposition 1 (Expansion Bound).** For any mapping `f : X → Y` and subset `A : Set X`,
every element `x ∈ A` satisfies `f x ∈ f '' A` and therefore `x ∈ f ⁻¹' (f '' A)`, yielding
`A ⊆ f ⁻¹' (f '' A)`. -/
theorem subset_preimage_image {X Y : Type*} (f : X → Y) (A : Set X) :
    A ⊆ f ⁻¹' (f '' A) := by
  intro x hx
  have h_img : f x ∈ f '' A := by
    rw [Set.mem_image]
    exact ⟨x, hx, rfl⟩
  rw [Set.mem_preimage]
  exact h_img

end ImagePreimageCompProp1Expansion
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
