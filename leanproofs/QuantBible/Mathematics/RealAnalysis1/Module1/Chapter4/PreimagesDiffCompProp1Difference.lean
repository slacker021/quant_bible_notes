import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Preimages of Differences and Complements — Proposition 1 (Set Difference)

This module formalizes Proposition 1 of `Proof of Preimages of Differences and Complements`:
for any mapping `f : X → Y` and arbitrary subsets `A', B' : Set Y`,
`f ⁻¹' (A' \ B') = f ⁻¹' A' \ f ⁻¹' B'`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
namespace PreimagesDiffCompProp1Difference

/-- For any mapping `f : X → Y` and subsets `A' B' : Set Y`, the preimage of the set
difference `A' \ B'` equals the difference of the preimages `f ⁻¹' A' \ f ⁻¹' B'`. -/
theorem preimage_diff {X Y : Type*} (f : X → Y) (A' B' : Set Y) :
    f ⁻¹' (A' \ B') = f ⁻¹' A' \ f ⁻¹' B' := by
  apply Set.ext
  intro x
  calc
    x ∈ f ⁻¹' (A' \ B') ↔ f x ∈ A' \ B' := Set.mem_preimage
    _ ↔ f x ∈ A' ∧ f x ∉ B' := (Iff.rfl : f x ∈ A' \ B' ↔ f x ∈ A' ∧ f x ∉ B')
    _ ↔ x ∈ f ⁻¹' A' ∧ x ∉ f ⁻¹' B' :=
      and_congr (Iff.symm Set.mem_preimage) (not_congr (Iff.symm Set.mem_preimage))
    _ ↔ x ∈ f ⁻¹' A' \ f ⁻¹' B' :=
      (Iff.rfl : x ∈ f ⁻¹' A' ∧ x ∉ f ⁻¹' B' ↔ x ∈ f ⁻¹' A' \ f ⁻¹' B')

end PreimagesDiffCompProp1Difference
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
