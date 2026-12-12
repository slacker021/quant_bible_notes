import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Fundamental Boolean Properties of Preimages — Lemma 3 (Union Preservation)

Formalizes Lemma 3 of *Proof of Fundamental Boolean Properties of Preimages*: for any mapping
`f : X → Y` and subsets `A', B' ⊆ Y`, the preimage of the union equals the union of the
preimages, `f ⁻¹' (A' ∪ B') = f ⁻¹' A' ∪ f ⁻¹' B'`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.PreimagesLemma3Union

/-- For any mapping `f : X → Y` and subsets `A', B' : Set Y`, the preimage of `A' ∪ B'` equals
the union `f ⁻¹' A' ∪ f ⁻¹' B'`. Proved via `Set.ext` and the reversible membership
equivalence chain using `Set.mem_preimage` and `Set.mem_union`. -/
theorem preimage_union {X Y : Type*} (f : X → Y) (A' B' : Set Y) :
    f ⁻¹' (A' ∪ B') = f ⁻¹' A' ∪ f ⁻¹' B' := by
  apply Set.ext
  intro x
  calc
    x ∈ f ⁻¹' (A' ∪ B') ↔ f x ∈ A' ∪ B' := by rw [Set.mem_preimage]
    _ ↔ f x ∈ A' ∨ f x ∈ B' := by rw [Set.mem_union]
    _ ↔ x ∈ f ⁻¹' A' ∨ x ∈ f ⁻¹' B' := by rw [Set.mem_preimage, Set.mem_preimage]
    _ ↔ x ∈ f ⁻¹' A' ∪ f ⁻¹' B' := by rw [Set.mem_union]

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.PreimagesLemma3Union
