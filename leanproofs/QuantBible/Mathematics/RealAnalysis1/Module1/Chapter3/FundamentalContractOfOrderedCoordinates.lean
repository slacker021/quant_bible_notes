import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

set_option linter.style.header false

/-!
# Fundamental Contract of Ordered Coordinates

Formalization of the proof of the Fundamental Contract of Ordered Coordinates using the
Kuratowski definition of an ordered pair `(x, y) := {{x}, {x, y}}` for arbitrary objects
`x y u v : α`:
- **Kuratowski Definition**: `kuratowskiPair x y := ({{x}, {x, y}} : Set (Set α))`
- **Sufficiency**: `(x = u ∧ y = v) → kuratowskiPair x y = kuratowskiPair u v`
- **Necessity**: `kuratowskiPair x y = kuratowskiPair u v → (x = u ∧ y = v)` via case
  analysis on `x = y` vs `x ≠ y`
- **Equivalence**: `kuratowskiPair x y = kuratowskiPair u v ↔ (x = u ∧ y = v)`
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3
namespace FundamentalContractOfOrderedCoordinates

/-- The Kuratowski ordered pair `(x, y)` defined as the set `{{x}, {x, y}} : Set (Set α)`. -/
def kuratowskiPair {α : Type*} (x y : α) : Set (Set α) :=
  ({{x}, {x, y}} : Set (Set α))

/-- Collapsing a duplicate pair `{a, a}` to the singleton `{a}`. -/
private theorem pair_self_eq_singleton {β : Type*} (a : β) :
    ({a, a} : Set β) = {a} := by
  apply Set.ext
  intro z
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, or_self]

/-- Extracting equality of elements from equality of singletons `{a} = {b}`. -/
private theorem eq_of_singleton_eq {β : Type*} {a b : β}
    (h : ({a} : Set β) = {b}) : a = b := by
  have ha : a ∈ ({b} : Set β) := by
    rw [← h]
    exact Set.mem_singleton_iff.mpr rfl
  exact Set.mem_singleton_iff.mp ha

/-- **Sufficiency**: If `x = u ∧ y = v`, then `kuratowskiPair x y = kuratowskiPair u v`. -/
theorem fundamental_contract_sufficiency
    {α : Type*} (x y u v : α)
    (h : x = u ∧ y = v) :
    kuratowskiPair x y = kuratowskiPair u v := by
  rcases h with ⟨hx, hy⟩
  calc
    kuratowskiPair x y = ({{x}, {x, y}} : Set (Set α)) := rfl
    _ = ({{u}, {u, v}} : Set (Set α)) := by rw [hx, hy]
    _ = kuratowskiPair u v := rfl

/-- **Necessity**: If `kuratowskiPair x y = kuratowskiPair u v`, then `x = u ∧ y = v`.
Evaluates the two exhaustive cases `x = y` and `x ≠ y`. -/
theorem fundamental_contract_necessity
    {α : Type*} (x y u v : α)
    (h : kuratowskiPair x y = kuratowskiPair u v) :
    x = u ∧ y = v := by
  have hSet : ({{x}, {x, y}} : Set (Set α)) = {{u}, {u, v}} := h
  by_cases hxy : x = y
  · -- Case 1: `x = y`
    have hLeftCollapse : ({{x}, {x, y}} : Set (Set α)) = {{x}} := by
      calc
        ({{x}, {x, y}} : Set (Set α)) = {{x}, {x, x}} := by rw [hxy]
        _ = {{x}, {x}} := by rw [pair_self_eq_singleton x]
        _ = {{x}} := by rw [pair_self_eq_singleton ({x} : Set α)]
    have hRightCollapse : ({{u}, {u, v}} : Set (Set α)) = {{x}} := by
      rw [← hSet, hLeftCollapse]
    have hSingU : ({u} : Set α) = {x} := by
      have hMem : ({u} : Set α) ∈ ({{u}, {u, v}} : Set (Set α)) :=
        Set.mem_insert_iff.mpr (Or.inl rfl)
      rw [hRightCollapse] at hMem
      exact Set.mem_singleton_iff.mp hMem
    have huEqX : u = x := eq_of_singleton_eq hSingU
    have hPairUV : ({u, v} : Set α) = {x} := by
      have hMem : ({u, v} : Set α) ∈ ({{u}, {u, v}} : Set (Set α)) :=
        Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
      rw [hRightCollapse] at hMem
      exact Set.mem_singleton_iff.mp hMem
    have hvEqX : v = x := by
      have hvMem : v ∈ ({x} : Set α) := by
        rw [← hPairUV]
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
      exact Set.mem_singleton_iff.mp hvMem
    have hStep8 : u = x ∧ v = x := ⟨huEqX, hvEqX⟩
    exact ⟨hStep8.1.symm, hxy.symm.trans hStep8.2.symm⟩
  · -- Case 2: `x ≠ y`
    have hLeftDistinct : ({x} : Set α) ≠ {x, y} := by
      intro hEq
      have hyMem : y ∈ ({x} : Set α) := by
        rw [hEq]
        exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
      have hyEqX : y = x := Set.mem_singleton_iff.mp hyMem
      exact hxy hyEqX.symm
    have hRightDistinct : ({u} : Set α) ≠ {u, v} := by
      intro hRightEq
      have hRightCollapse : ({{u}, {u, v}} : Set (Set α)) = {{u}} := by
        calc
          ({{u}, {u, v}} : Set (Set α)) = {{u}, {u}} := by rw [← hRightEq]
          _ = {{u}} := by rw [pair_self_eq_singleton ({u} : Set α)]
      have hLeftCollapse : ({{x}, {x, y}} : Set (Set α)) = {{u}} := by
        rw [hSet, hRightCollapse]
      have h1 : ({x} : Set α) = {u} := by
        have hMem : ({x} : Set α) ∈ ({{x}, {x, y}} : Set (Set α)) :=
          Set.mem_insert_iff.mpr (Or.inl rfl)
        rw [hLeftCollapse] at hMem
        exact Set.mem_singleton_iff.mp hMem
      have h2 : ({x, y} : Set α) = {u} := by
        have hMem : ({x, y} : Set α) ∈ ({{x}, {x, y}} : Set (Set α)) :=
          Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
        rw [hLeftCollapse] at hMem
        exact Set.mem_singleton_iff.mp hMem
      exact hLeftDistinct (h1.trans h2.symm)
    have huvNe : u ≠ v := by
      intro huv
      apply hRightDistinct
      rw [huv, pair_self_eq_singleton]
    have hSingXMem : ({x} : Set α) ∈ ({{u}, {u, v}} : Set (Set α)) := by
      rw [← hSet]
      exact Set.mem_insert_iff.mpr (Or.inl rfl)
    have hSingXEqU : ({x} : Set α) = {u} := by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hSingXMem
      cases hSingXMem with
      | inl hEq => exact hEq
      | inr hEq =>
        have huMem : u ∈ ({x} : Set α) := by
          rw [hEq]
          exact Set.mem_insert_iff.mpr (Or.inl rfl)
        have hvMem : v ∈ ({x} : Set α) := by
          rw [hEq]
          exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
        have huEqX : u = x := Set.mem_singleton_iff.mp huMem
        have hvEqX : v = x := Set.mem_singleton_iff.mp hvMem
        exact False.elim (huvNe (huEqX.trans hvEqX.symm))
    have hxEqU : x = u := eq_of_singleton_eq hSingXEqU
    have hPairXYMem : ({x, y} : Set α) ∈ ({{u}, {u, v}} : Set (Set α)) := by
      rw [← hSet]
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
    have hPairXYEqUV : ({x, y} : Set α) = {u, v} := by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hPairXYMem
      cases hPairXYMem with
      | inl hEq => exact False.elim (hLeftDistinct (hSingXEqU.trans hEq.symm))
      | inr hEq => exact hEq
    have hPairXYEqXV : ({x, y} : Set α) = {x, v} := by
      rw [hPairXYEqUV, ← hxEqU]
    have hyMemXV : y ∈ ({x, v} : Set α) := by
      rw [← hPairXYEqXV]
      exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr rfl))
    have hyEqV : y = v := by
      rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hyMemXV
      cases hyMemXV with
      | inl hyEqX => exact False.elim (hxy hyEqX.symm)
      | inr hyEqV => exact hyEqV
    exact ⟨hxEqU, hyEqV⟩

/-- **Theorem (Fundamental Contract of Ordered Coordinates)**:
For any type `α` and objects `x y u v : α`,
`kuratowskiPair x y = kuratowskiPair u v ↔ x = u ∧ y = v`. -/
theorem fundamental_contract_of_ordered_coordinates
    {α : Type*} (x y u v : α) :
    kuratowskiPair x y = kuratowskiPair u v ↔ x = u ∧ y = v :=
  ⟨fundamental_contract_necessity x y u v,
    fundamental_contract_sufficiency x y u v⟩

end FundamentalContractOfOrderedCoordinates
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3
