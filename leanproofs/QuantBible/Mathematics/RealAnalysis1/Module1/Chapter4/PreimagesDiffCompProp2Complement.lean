import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Preimages of Differences and Complements — Proposition 2 (Complementation)

This module formalizes Proposition 2 from
*Proof of Preimages of Differences and Complements* (Chapter 4):
for any mapping `f : X → Y` and subset `A' : Set Y`,
`f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ`.

Both proof methods from the note are formalized:
1. **Method 1 (Algebraic Reduction via Set Difference):** via `f ⁻¹' Set.univ = Set.univ`,
   complement-as-difference `Sᶜ = Set.univ \ S`, and preimage-of-difference
   `f ⁻¹' (S \ T) = f ⁻¹' S \ f ⁻¹' T`.
2. **Method 2 (Pointwise Verification):** via `Set.ext`, `Set.mem_preimage`, and
   `Set.mem_compl_iff`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
namespace PreimagesDiffCompProp2Complement

/-- The preimage of the total codomain `Set.univ` under `f : X → Y` equals `Set.univ`. -/
theorem preimage_univ {X Y : Type*} (f : X → Y) :
    f ⁻¹' Set.univ = Set.univ := by
  ext x
  rw [Set.mem_preimage]
  exact ⟨fun _ ↦ Set.mem_univ x, fun _ ↦ Set.mem_univ (f x)⟩

/-- Every set complement equals the set difference from the universal set `Set.univ`. -/
private theorem compl_eq_univ_sdiff {Z : Type*} (S : Set Z) :
    Sᶜ = Set.univ \ S := by
  ext x
  rw [Set.mem_compl_iff, (Iff.rfl : x ∈ Set.univ \ S ↔ x ∈ Set.univ ∧ x ∉ S)]
  exact ⟨fun hx ↦ ⟨Set.mem_univ x, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩

/-- Preimage distributes over set difference: `f ⁻¹' (S \ T) = f ⁻¹' S \ f ⁻¹' T`. -/
private theorem preimage_sdiff {X Y : Type*} (f : X → Y) (S T : Set Y) :
    f ⁻¹' (S \ T) = f ⁻¹' S \ f ⁻¹' T := by
  ext x
  -- Both sides unfold definitionally to `f x ∈ S ∧ f x ∉ T`.
  show f x ∈ S ∧ f x ∉ T ↔ f x ∈ S ∧ f x ∉ T
  exact Iff.rfl

/-- Proposition 2 (Method 1: Algebraic Reduction via Set Difference):
`f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ`. -/
theorem preimage_compl_method1 {X Y : Type*} (f : X → Y) (A' : Set Y) :
    f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ := by
  calc
    f ⁻¹' A'ᶜ = f ⁻¹' (Set.univ \ A') := by rw [compl_eq_univ_sdiff A']
    _ = f ⁻¹' Set.univ \ f ⁻¹' A' := preimage_sdiff f Set.univ A'
    _ = Set.univ \ f ⁻¹' A' := by rw [preimage_univ f]
    _ = (f ⁻¹' A')ᶜ := (compl_eq_univ_sdiff (f ⁻¹' A')).symm

/-- Proposition 2 (Method 2: Pointwise Verification): `f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ`.
In Lean's typed `Set` representation, `f x ∈ Set.univ` and `x ∈ Set.univ` hold by typing
for every `x : X`, reducing the equivalence chain directly to `Set.mem_preimage` and
`Set.mem_compl_iff`. -/
theorem preimage_compl_method2 {X Y : Type*} (f : X → Y) (A' : Set Y) :
    f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ := by
  apply Set.ext
  intro x
  calc
    x ∈ f ⁻¹' A'ᶜ ↔ f x ∈ A'ᶜ := by rw [Set.mem_preimage]
    _ ↔ f x ∉ A' := by rw [Set.mem_compl_iff]
    _ ↔ x ∉ f ⁻¹' A' := by rw [Set.mem_preimage]
    _ ↔ x ∈ (f ⁻¹' A')ᶜ := by rw [Set.mem_compl_iff]

/-- Proposition 2 (Preimage of a Complement):
for any mapping `f : X → Y` and subset `A' : Set Y`, `f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ`. -/
theorem preimage_compl {X Y : Type*} (f : X → Y) (A' : Set Y) :
    f ⁻¹' A'ᶜ = (f ⁻¹' A')ᶜ :=
  preimage_compl_method1 f A'

end PreimagesDiffCompProp2Complement
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
