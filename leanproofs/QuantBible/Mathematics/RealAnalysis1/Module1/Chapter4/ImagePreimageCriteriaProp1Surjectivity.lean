import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Image-Preimage Criteria for Surjectivity and Bijectivity — Proposition 1

Formalization of Proposition 1 (Surjectivity Criterion) from Chapter 4
(`Proof of Image-Preimage Criteria for Surjectivity and Bijectivity`):
a mapping `f : X → Y` is surjective if and only if `f '' (f ⁻¹' B') = B'`
for every subset `B' : Set Y`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
namespace ImagePreimageCriteriaProp1Surjectivity

/-- Contraction bound for image and preimage operators: for any mapping `f : X → Y`
and any subset `B' : Set Y`, `f '' (f ⁻¹' B') ⊆ B'`. -/
theorem image_preimage_contraction {X Y : Type*} (f : X → Y) (B' : Set Y) :
    f '' (f ⁻¹' B') ⊆ B' := by
  intro y hy
  rcases hy with ⟨x, hx, hxy⟩
  rw [← hxy]
  exact hx

/-- Proposition 1 (Surjectivity Criterion): a mapping `f : X → Y` is surjective
if and only if every subset `B' : Set Y` satisfies `f '' (f ⁻¹' B') = B'`. -/
theorem surjective_iff_image_preimage_eq {X Y : Type*} (f : X → Y) :
    Function.Surjective f ↔ ∀ B' : Set Y, f '' (f ⁻¹' B') = B' := by
  constructor
  · intro hf B'
    apply Set.Subset.antisymm
    · exact image_preimage_contraction f B'
    · intro y hy
      obtain ⟨x, hxy⟩ := hf y
      have hx : x ∈ f ⁻¹' B' := by
        rw [Set.mem_preimage, hxy]
        exact hy
      exact ⟨x, hx, hxy⟩
  · intro h y
    have hY : f '' (f ⁻¹' Set.univ) = Set.univ := h Set.univ
    have h_sub_univ : f '' (f ⁻¹' Set.univ) ⊆ f '' Set.univ := by
      intro z hz
      rcases hz with ⟨x, _, hxz⟩
      exact ⟨x, Set.mem_univ x, hxz⟩
    have h_univ_sub : f '' Set.univ ⊆ Set.univ := Set.subset_univ (f '' Set.univ)
    have hY_sub : Set.univ ⊆ f '' Set.univ := by
      intro z hz
      have hz' : z ∈ f '' (f ⁻¹' Set.univ) := by
        rw [hY]
        exact hz
      exact h_sub_univ hz'
    have h_range : f '' Set.univ = Set.univ :=
      Set.Subset.antisymm h_univ_sub hY_sub
    have hy_univ : y ∈ f '' Set.univ := by
      rw [h_range]
      exact Set.mem_univ y
    rcases hy_univ with ⟨x, _, hxy⟩
    exact ⟨x, hxy⟩

end ImagePreimageCriteriaProp1Surjectivity
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
