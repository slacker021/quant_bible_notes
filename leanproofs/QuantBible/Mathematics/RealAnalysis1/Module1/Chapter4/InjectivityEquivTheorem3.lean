import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Equivalent Characterizations of Injectivity — Theorem 3

Formalization of Theorem 3 ((3) ⇒ (4)) from *Proof of Equivalent Characterizations of
Injectivity*: if the direct image under `f : X → Y` preserves all binary intersections, then
`f` maps disjoint subsets of `X` to disjoint subsets of `Y`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem3

/-- If `f : X → Y` preserves binary intersections under direct images, then `f` sends any two
subsets `A, B ⊆ X` with `A ∩ B = ∅` to subsets with `f '' A ∩ f '' B = ∅`. -/
theorem image_inter_empty_of_image_inter
    {X Y : Type*} (f : X → Y)
    (h : ∀ U V : Set X, f '' (U ∩ V) = f '' U ∩ f '' V) :
    ∀ A B : Set X, A ∩ B = ∅ → f '' A ∩ f '' B = ∅ := by
  intro A B hAB
  calc
    f '' A ∩ f '' B = f '' (A ∩ B) := (h A B).symm
    _ = f '' ∅ := by rw [hAB]
    _ = ∅ := by rw [Set.image_empty]

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem3
