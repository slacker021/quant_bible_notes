import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Equivalent Characterizations of Injectivity — Theorem 5

Formalization of Theorem 5 (`(5) => (1)`) from
*Proof of Equivalent Characterizations of Injectivity*:
if a mapping `f : X → Y` satisfies `f '' (A \ B) = f '' A \ f '' B` for all subsets
`A, B : Set X` with `B ⊆ A`, then `f` is injective.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem5

/-- If `f '' (A \ B) = f '' A \ f '' B` holds for all subsets `B ⊆ A` of `X`, then `f` is
injective. -/
theorem injective_of_image_sdiff_eq_sdiff_image {X Y : Type*} (f : X → Y)
    (h : ∀ A B : Set X, B ⊆ A → f '' (A \ B) = f '' A \ f '' B) :
    Function.Injective f := by
  intro x₁ x₂ hfx
  by_contra hne
  let A : Set X := {x₁, x₂}
  let B : Set X := {x₂}
  have hBA : B ⊆ A := by
    intro x hx
    simp only [A, B, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    exact Or.inr hx
  have hAB : A \ B = {x₁} := by
    ext x
    have hmem_sdiff : x ∈ A \ B ↔ x ∈ A ∧ x ∉ B := Iff.rfl
    rw [hmem_sdiff]
    simp only [A, B, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      rcases hx.1 with rfl | rfl
      · rfl
      · exact False.elim (hx.2 rfl)
    · rintro rfl
      exact ⟨Or.inl rfl, hne⟩
  have himgA : f '' A = {f x₁} := by
    ext y
    simp only [A, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · rfl
      · exact hfx.symm
    · rintro rfl
      exact ⟨x₁, Or.inl rfl, rfl⟩
  have himgB : f '' B = {f x₁} := by
    ext y
    simp only [B, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, rfl, rfl⟩
      exact hfx.symm
    · rintro rfl
      exact ⟨x₂, rfl, hfx.symm⟩
  have himg_diff : f '' (A \ B) = f '' A \ f '' B := h A B hBA
  rw [hAB, Set.image_singleton, himgA, himgB] at himg_diff
  have hempty : ({f x₁} : Set Y) = ∅ := by
    rw [himg_diff]
    ext y
    have hmem_sdiff :
        y ∈ ({f x₁} : Set Y) \ {f x₁} ↔
          y ∈ ({f x₁} : Set Y) ∧ y ∉ ({f x₁} : Set Y) := Iff.rfl
    rw [hmem_sdiff]
    simp only [Set.mem_empty_iff_false]
    exact ⟨fun ⟨hy, hny⟩ ↦ hny hy, False.elim⟩
  have hmem : f x₁ ∈ ({f x₁} : Set Y) := by
    simp only [Set.mem_singleton_iff]
  rw [hempty] at hmem
  exact Set.notMem_empty (f x₁) hmem

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.InjectivityEquivTheorem5
