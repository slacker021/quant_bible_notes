import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Composition of Image and Preimage Operators — Proposition 2 (Contraction Bound)

Formalization of Proposition 2 from:
*Mathematics / Real Analysis 1 / Module 1 / Chapter 4:
Proof of Composition of Image and Preimage Operators*.

Given a mapping `f : X → Y` and a subset `B' : Set Y`, the direct image of the preimage
satisfies the contraction inclusion `f '' (f ⁻¹' B') ⊆ B'`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
namespace ImagePreimageCompProp2Contraction

/-- **Proposition 2 (Contraction Bound):** For any mapping `f : X → Y` and any subset
`B' : Set Y`, the direct image of the preimage of `B'` under `f` is contained in `B'`,
i.e., `f '' (f ⁻¹' B') ⊆ B'`. -/
theorem image_preimage_subset {X Y : Type*} (f : X → Y) (B' : Set Y) :
    f '' (f ⁻¹' B') ⊆ B' := by
  cases Classical.em (f '' (f ⁻¹' B') = ∅) with
  | inl h_empty =>
    rw [h_empty]
    exact Set.empty_subset B'
  | inr _h_ne =>
    intro y hy
    rw [Set.mem_image] at hy
    cases hy with
    | intro x hx =>
      cases hx with
      | intro hx_pre hfx =>
        rw [Set.mem_preimage] at hx_pre
        rw [hfx] at hx_pre
        exact hx_pre

end ImagePreimageCompProp2Contraction
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
