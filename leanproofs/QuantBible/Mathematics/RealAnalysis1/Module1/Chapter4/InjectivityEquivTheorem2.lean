import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Equivalent Characterizations of Injectivity — Theorem 2 ((2) ⇒ (3))

Formalizes Theorem 2 from *Proof of Equivalent Characterizations of Injectivity*
(Real Analysis 1, Module 1, Chapter 4): if `f ⁻¹' (f '' S) = S` for every subset `S : Set X`,
then `f '' (A ∩ B) = f '' A ∩ f '' B` for all subsets `A B : Set X`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem2

/-- If every subset `S` of `X` equals the preimage of its direct image under `f`, then `f`
preserves binary intersections under direct images: `f '' (A ∩ B) = f '' A ∩ f '' B` for all
subsets `A, B ⊆ X`. -/
theorem image_inter_eq_of_preimage_image_eq
    {X Y : Type*} (f : X → Y) :
    (∀ S : Set X, f ⁻¹' (f '' S) = S) →
      ∀ A B : Set X, f '' (A ∩ B) = f '' A ∩ f '' B := by
  intro h A B
  have h_fwd : f '' (A ∩ B) ⊆ f '' A ∩ f '' B := by
    intro y hy
    cases hy with
    | intro x hx =>
      cases hx with
      | intro hxAB hfx =>
        cases hxAB with
        | intro hxA hxB =>
          exact ⟨⟨x, hxA, hfx⟩, ⟨x, hxB, hfx⟩⟩
  have h_rev : f '' A ∩ f '' B ⊆ f '' (A ∩ B) := by
    intro y hy
    cases hy with
    | intro hyA hyB =>
      cases hyA with
      | intro x hx =>
        cases hx with
        | intro hxA hfx =>
          have hfxB : f x ∈ f '' B := by
            rw [hfx]
            exact hyB
          have hx_pre : x ∈ f ⁻¹' (f '' B) := hfxB
          rw [h B] at hx_pre
          exact ⟨x, ⟨hxA, hx_pre⟩, hfx⟩
  exact Set.Subset.antisymm h_fwd h_rev

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem2
