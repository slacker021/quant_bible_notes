import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Fundamental Boolean Properties of Preimages — Lemma 2

Formalization of Lemma 2 from *Proof of Fundamental Boolean Properties of Preimages*:
for any mapping `f : X → Y` and arbitrary subsets `A', B' ⊆ Y`, preimages preserve
binary intersections, i.e., `f ⁻¹' (A' ∩ B') = f ⁻¹' A' ∩ f ⁻¹' B'`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
namespace PreimagesLemma2Intersection

/-- **Lemma 2 (Intersection Preservation of Preimages).**
For any function `f : X → Y` and subsets `A', B' : Set Y`, the preimage of the
intersection equals the intersection of the preimages:
`f ⁻¹' (A' ∩ B') = f ⁻¹' A' ∩ f ⁻¹' B'`.

Proved by set extensionality (`Set.ext`) and the four-step chain of logical
equivalences using `Set.mem_preimage` and `Set.mem_inter_iff`. -/
theorem preimage_inter {X Y : Type*} (f : X → Y) (A' B' : Set Y) :
    f ⁻¹' (A' ∩ B') = f ⁻¹' A' ∩ f ⁻¹' B' := by
  apply Set.ext
  intro x
  calc
    x ∈ f ⁻¹' (A' ∩ B') ↔ f x ∈ A' ∩ B' := by rw [Set.mem_preimage]
    _ ↔ f x ∈ A' ∧ f x ∈ B' := by rw [Set.mem_inter_iff]
    _ ↔ x ∈ f ⁻¹' A' ∧ x ∈ f ⁻¹' B' := by rw [Set.mem_preimage, Set.mem_preimage]
    _ ↔ x ∈ f ⁻¹' A' ∩ f ⁻¹' B' := by rw [Set.mem_inter_iff]

end PreimagesLemma2Intersection
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
