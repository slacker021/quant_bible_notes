import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Properties of the Direct Image — Proposition 1 (Monotonicity)

This file formalizes Proposition 1 of *Proof of Properties of the Direct Image* (Chapter 4):
monotonicity of the direct image under subset inclusion (`A ⊆ B → f '' A ⊆ f '' B`), together
with the counterexample demonstrating that the converse (`f '' A ⊆ f '' B → A ⊆ B`) fails in
general.

## Main Results

- `directImage_mono`: If `A ⊆ B`, then `f '' A ⊆ f '' B`.
- `directImage_mono_converse_counterexample`: Concrete counterexample using the constant map
  `f : ℕ → ℕ` (`f _ = 0`) with `A = {1}` and `B = {2}`, giving `f '' A = {0}`, `f '' B = {0}`,
  `f '' A ⊆ f '' B`, `(1 : ℕ) ∈ A`, `(1 : ℕ) ∉ B`, and `¬ A ⊆ B`.
- `directImage_mono_converse_false`: General refutation of the converse implication.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp1Monotonicity

/-- **Proposition 1 (Monotonicity of the direct image).**
For any mapping `f : X → Y` and arbitrary subsets `A, B : Set X`, if `A ⊆ B`, then
`f '' A ⊆ f '' B`. When `f '' A = ∅` (in particular when `A = ∅`, since `f '' ∅ = ∅`),
the inclusion holds vacuously. -/
theorem directImage_mono {X Y : Type*} (f : X → Y) (A B : Set X) (hAB : A ⊆ B) :
    f '' A ⊆ f '' B := by
  intro y hy
  rw [Set.mem_image] at hy ⊢
  rcases hy with ⟨x, hxA, hxy⟩
  exact ⟨x, hAB hxA, hxy⟩

/-- Concrete counterexample showing that the converse of Proposition 1 fails in general:
for the constant map `f : ℕ → ℕ` (`f _ = 0`), `A = {1}`, and `B = {2}`, we have
`f '' A = {0}` and `f '' B = {0}`, so `f '' A ⊆ f '' B` by reflexivity, yet `¬ A ⊆ B`
because `1 ∈ A` and `1 ∉ B`. -/
theorem directImage_mono_converse_counterexample :
    ∃ (f : ℕ → ℕ) (A B : Set ℕ),
      f '' A = {0} ∧ f '' B = {0} ∧ f '' A ⊆ f '' B ∧
        (1 : ℕ) ∈ A ∧ (1 : ℕ) ∉ B ∧ ¬ A ⊆ B := by
  refine ⟨fun _ ↦ 0, {1}, {2}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Set.image_singleton]
  · rw [Set.image_singleton]
  · rw [Set.image_singleton, Set.image_singleton]
  · exact Set.mem_singleton_iff.mpr rfl
  · intro hMem
    rw [Set.mem_singleton_iff] at hMem
    exact absurd hMem (by decide)
  · intro hSub
    have hMem : (1 : ℕ) ∈ ({2} : Set ℕ) := hSub (Set.mem_singleton_iff.mpr rfl)
    rw [Set.mem_singleton_iff] at hMem
    exact absurd hMem (by decide)

/-- The converse of Proposition 1 fails in general: `f '' A ⊆ f '' B` does not imply
`A ⊆ B`. -/
theorem directImage_mono_converse_false :
    ¬ ∀ (X Y : Type) (f : X → Y) (A B : Set X), f '' A ⊆ f '' B → A ⊆ B := by
  intro h
  rcases directImage_mono_converse_counterexample with
    ⟨f, A, B, _, _, hImgSub, _, _, hNotSub⟩
  exact hNotSub (h ℕ ℕ f A B hImgSub)

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp1Monotonicity
