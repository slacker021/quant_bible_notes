import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Equivalent Characterizations of Injectivity: Theorem 4

Formalization of Theorem 4 from *Proof of Equivalent Characterizations of Injectivity*
(equivalence `(4) => (5)`): if `f : X → Y` maps disjoint subsets of `X` to disjoint subsets
of `Y`, then `f '' (A \ B) = f '' A \ f '' B` for all `A, B : Set X` with `B ⊆ A`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem4

/--
Theorem 4 (`(4) => (5)`): if `f : X → Y` preserves disjointness of images, then for all
subsets `A, B ⊆ X` with `B ⊆ A`, `f '' (A \ B) = f '' A \ f '' B`.
-/
theorem image_sdiff_eq_of_disjoint_images
    {X Y : Type*} (f : X → Y)
    (hdisj : ∀ U V : Set X, U ∩ V = ∅ → f '' U ∩ f '' V = ∅) :
    ∀ A B : Set X, B ⊆ A → f '' (A \ B) = f '' A \ f '' B := by
  intro A B _hBA
  have hAB_disj : (A \ B) ∩ B = ∅ := by
    apply Set.ext
    intro x
    exact ⟨fun ⟨⟨_, hxB⟩, hxB'⟩ ↦ hxB hxB', False.elim⟩
  have himg_disj : f '' (A \ B) ∩ f '' B = ∅ := hdisj (A \ B) B hAB_disj
  have himg_sub : f '' (A \ B) ⊆ f '' A := by
    intro y hy
    obtain ⟨x, hx, hfx⟩ := hy
    exact ⟨x, hx.1, hfx⟩
  have hfwd : f '' (A \ B) ⊆ f '' A \ f '' B := by
    intro y hy
    constructor
    · exact himg_sub hy
    · intro hyB
      have hy_inter : y ∈ f '' (A \ B) ∩ f '' B := ⟨hy, hyB⟩
      rw [himg_disj] at hy_inter
      exact hy_inter
  have hrev : f '' A \ f '' B ⊆ f '' (A \ B) := by
    intro y hy
    obtain ⟨x, hxA, hfx⟩ := hy.1
    have hxB : x ∉ B := by
      intro hx_in_B
      apply hy.2
      exact ⟨x, hx_in_B, hfx⟩
    exact ⟨x, ⟨hxA, hxB⟩, hfx⟩
  exact Set.Subset.antisymm hfwd hrev

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem4
