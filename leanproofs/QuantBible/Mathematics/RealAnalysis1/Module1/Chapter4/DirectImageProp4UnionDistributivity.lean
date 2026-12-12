import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Properties of the Direct Image — Proposition 4 (Union Distributivity)

Formalization of Proposition 4 from *Proof of Properties of the Direct Image*
(Real Analysis 1, Module 1, Chapter 4): for any mapping `f : X → Y` and arbitrary
subsets `A, B : Set X`, the direct image distributes over set union:
`f '' (A ∪ B) = f '' A ∪ f '' B`.

Both inclusions hold unconditionally, including when `A ∪ B = ∅`, `A = ∅`, or `B = ∅`.

## Main results

* `directImage_union_subset`: Forward inclusion `f '' (A ∪ B) ⊆ f '' A ∪ f '' B`.
* `union_directImage_subset`: Reverse inclusion `f '' A ∪ f '' B ⊆ f '' (A ∪ B)`.
* `directImage_union`: Union distributivity `f '' (A ∪ B) = f '' A ∪ f '' B`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4

namespace DirectImageProp4UnionDistributivity

/-- Forward inclusion of union distributivity for the direct image:
for any `f : X → Y` and `A B : Set X`, `f '' (A ∪ B) ⊆ f '' A ∪ f '' B`. -/
theorem directImage_union_subset
    {X Y : Type*} (f : X → Y) (A B : Set X) :
    f '' (A ∪ B) ⊆ f '' A ∪ f '' B := by
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  rcases hx with hxA | hxB
  · exact Or.inl ⟨x, hxA, rfl⟩
  · exact Or.inr ⟨x, hxB, rfl⟩

/-- Reverse inclusion of union distributivity for the direct image:
for any `f : X → Y` and `A B : Set X`, `f '' A ∪ f '' B ⊆ f '' (A ∪ B)`. -/
theorem union_directImage_subset
    {X Y : Type*} (f : X → Y) (A B : Set X) :
    f '' A ∪ f '' B ⊆ f '' (A ∪ B) := by
  have hA : A ⊆ A ∪ B := Set.subset_union_left
  have hB : B ⊆ A ∪ B := Set.subset_union_right
  have hfA : f '' A ⊆ f '' (A ∪ B) := Set.image_mono hA
  have hfB : f '' B ⊆ f '' (A ∪ B) := Set.image_mono hB
  exact Set.union_subset hfA hfB

/-- Union distributivity for the direct image (Proposition 4):
for any `f : X → Y` and `A B : Set X`, `f '' (A ∪ B) = f '' A ∪ f '' B`. -/
theorem directImage_union
    {X Y : Type*} (f : X → Y) (A B : Set X) :
    f '' (A ∪ B) = f '' A ∪ f '' B :=
  Set.Subset.antisymm
    (directImage_union_subset f A B)
    (union_directImage_subset f A B)

end DirectImageProp4UnionDistributivity

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
