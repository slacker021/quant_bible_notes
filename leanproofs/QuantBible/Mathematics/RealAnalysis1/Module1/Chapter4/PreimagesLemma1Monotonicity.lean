import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Fundamental Boolean Properties of Preimages — Lemma 1 (Monotonicity)

This file formalizes Lemma 1 of the proof of the fundamental Boolean properties of preimages:
if `f : X → Y` and `A' ⊆ B'` as subsets of `Y`, then `f ⁻¹' A' ⊆ f ⁻¹' B'`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.PreimagesLemma1Monotonicity

/-- Monotonicity of preimages under subset inclusion: for any mapping `f : X → Y` and any
subsets `A', B' ⊆ Y`, if `A' ⊆ B'`, then `f ⁻¹' A' ⊆ f ⁻¹' B'`. -/
theorem preimage_monotonicity {X Y : Type*} (f : X → Y) (A' B' : Set Y)
    (h : A' ⊆ B') : f ⁻¹' A' ⊆ f ⁻¹' B' := by
  cases Classical.em (f ⁻¹' A' = ∅) with
  | inl h_empty =>
    rw [h_empty]
    exact Set.empty_subset (f ⁻¹' B')
  | inr _ =>
    intro x hx
    have hfxA : f x ∈ A' := Set.mem_preimage.mp hx
    have hfxB : f x ∈ B' := h hfxA
    exact Set.mem_preimage.mpr hfxB

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.PreimagesLemma1Monotonicity
