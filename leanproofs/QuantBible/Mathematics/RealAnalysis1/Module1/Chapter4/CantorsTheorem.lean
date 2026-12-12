import Mathlib.Data.Set.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Order

set_option linter.style.header false

/-!
# Cantor's Theorem

This file formalizes Cantor's theorem for an arbitrary type `X`, following the proof in
`Proof of Cantor's Theorem.md`:

1. **Weak Cardinality Dominance:** The singleton map `x ↦ {x}` is injective from `X` into
   `Set X`, establishing `#X ≤ #(Set X)`.
2. **Strict Cardinality Separation:** For any `g : X → Set X`, the diagonal set
   `{x : X | x ∉ g x}` is not in the range of `g`, so no surjection and no bijection
   `X → Set X` exists.
3. **Strict Inequality:** Combining weak dominance with non-existence of a bijection yields
   `#X < #(Set X)`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.CantorsTheorem

open scoped Cardinal

/-- The singleton embedding map `x ↦ {x}` from `X` into its power set `Set X`. -/
def singletonMap (X : Type*) (x : X) : Set X := {x}

/-- The singleton map `x ↦ {x}` is injective: `{x₁} = {x₂}` implies `x₁ = x₂` by
extensionality and singleton membership. -/
theorem singletonMap_injective (X : Type*) : Function.Injective (singletonMap X) := by
  intro x₁ x₂ h
  have hset : ({x₁} : Set X) = {x₂} := h
  have hmem : x₁ ∈ ({x₂} : Set X) := by
    rw [← hset]
    exact Set.mem_singleton_iff.mpr rfl
  exact Set.mem_singleton_iff.mp hmem

/-- Weak cardinality dominance: there exists an injective map `X → Set X`. -/
theorem exists_injective (X : Type*) : ∃ f : X → Set X, Function.Injective f :=
  ⟨singletonMap X, singletonMap_injective X⟩

/-- Weak cardinality dominance in cardinal form: `#X ≤ #(Set X)`. -/
theorem cardinal_le (X : Type*) : #X ≤ #(Set X) :=
  Cardinal.mk_le_of_injective (singletonMap_injective X)

/-- The Cantor diagonal set `{x : X | x ∉ g x}` associated with a map `g : X → Set X`. -/
def diagonalSet {X : Type*} (g : X → Set X) : Set X := {x : X | x ∉ g x}

/-- Membership characterization of the diagonal set: `x ∈ diagonalSet g ↔ x ∉ g x`. -/
theorem mem_diagonalSet_iff {X : Type*} (g : X → Set X) (x : X) :
    x ∈ diagonalSet g ↔ x ∉ g x :=
  Iff.rfl

/-- The diagonal set `diagonalSet g` has no preimage under `g`. -/
theorem diagonalSet_not_in_range {X : Type*} (g : X → Set X) :
    ∀ d : X, g d ≠ diagonalSet g := by
  intro d hd
  by_cases hmem : d ∈ diagonalSet g
  · have hnot : d ∉ g d := (mem_diagonalSet_iff g d).mp hmem
    rw [hd] at hnot
    exact hnot hmem
  · have hnot : d ∉ g d := by
      rw [hd]
      exact hmem
    exact hmem ((mem_diagonalSet_iff g d).mpr hnot)

/-- Strict cardinality separation: no map `g : X → Set X` is surjective. -/
theorem no_surjection (X : Type*) : ¬ ∃ g : X → Set X, Function.Surjective g := by
  rintro ⟨g, hg⟩
  obtain ⟨d, hd⟩ := hg (diagonalSet g)
  exact diagonalSet_not_in_range g d hd

/-- No map `b : X → Set X` is bijective. -/
theorem no_bijection (X : Type*) : ¬ ∃ b : X → Set X, Function.Bijective b := by
  rintro ⟨b, hb⟩
  exact no_surjection X ⟨b, hb.2⟩

/-- Cardinality inequality `#X ≠ #(Set X)` derived from the non-existence of a surjection. -/
theorem cardinal_ne (X : Type*) : #X ≠ #(Set X) := by
  intro h
  obtain ⟨e⟩ := Cardinal.eq.mp h
  exact no_surjection X ⟨e, fun s ↦ ⟨e.symm s, e.apply_symm_apply s⟩⟩

/-- Cantor's theorem (functional form): there exists an injection `X → Set X`, and no
surjection `X → Set X` exists. -/
theorem cantors_theorem_function (X : Type*) :
    (∃ f : X → Set X, Function.Injective f) ∧ ¬ ∃ g : X → Set X, Function.Surjective g :=
  ⟨exists_injective X, no_surjection X⟩

/-- Cantor's theorem (cardinal form): for every type `X`, `#X < #(Set X)`. -/
theorem cantors_theorem (X : Type*) : #X < #(Set X) :=
  lt_of_le_of_ne (cardinal_le X) (cardinal_ne X)

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.CantorsTheorem
