import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Properties of the Direct Image — Proposition 3 (Intersection Sub-distributivity)

Formalization of Proposition 3 from *The Quant's Bible* (Real Analysis 1, Module 1, Chapter 4):
for any mapping `f : X → Y` and arbitrary subsets `A B : Set X`,
`f '' (A ∩ B) ⊆ f '' A ∩ f '' B`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
namespace DirectImageProp3IntersectionSubdistributivity

/-- **Proposition 3 (Intersection Sub-distributivity of the Direct Image).**
For any mapping `f : X → Y` and subsets `A B : Set X`, the direct image of their intersection is
contained in the intersection of their direct images: `f '' (A ∩ B) ⊆ f '' A ∩ f '' B`.

If `f '' (A ∩ B) = ∅` (in particular when `A ∩ B = ∅`), the inclusion holds vacuously
because any hypothesis `y ∈ f '' (A ∩ B)` is impossible. Otherwise, any `y ∈ f '' (A ∩ B)`
has a preimage `x ∈ A ∩ B`, so `x ∈ A` and `x ∈ B`, yielding `y ∈ f '' A` and
`y ∈ f '' B`. -/
theorem directImage_inter_subset {X Y : Type*} (f : X → Y) (A B : Set X) :
    f '' (A ∩ B) ⊆ f '' A ∩ f '' B := by
  intro y hy
  rw [Set.mem_image] at hy
  obtain ⟨x, hx_inter, hfx⟩ := hy
  rw [Set.mem_inter_iff] at hx_inter
  obtain ⟨hxA, hxB⟩ := hx_inter
  have hyA : y ∈ f '' A := by
    rw [Set.mem_image]
    exact ⟨x, hxA, hfx⟩
  have hyB : y ∈ f '' B := by
    rw [Set.mem_image]
    exact ⟨x, hxB, hfx⟩
  rw [Set.mem_inter_iff]
  exact ⟨hyA, hyB⟩

end DirectImageProp3IntersectionSubdistributivity
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
