import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Empty Set is a Subset of Any Set

Formalization of both the direct (vacuous truth) and indirect (contradiction) proofs that
`(∅ : Set α) ⊆ E` for any set `E : Set α`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2.EmptySetSubset

/-- **Direct Method (Vacuous Truth)**: For any type `α` and arbitrary set `E : Set α`,
`(∅ : Set α) ⊆ E` holds vacuously because `∀ x, x ∉ (∅ : Set α)`. -/
theorem empty_subset_direct {α : Type*} (E : Set α) : (∅ : Set α) ⊆ E := by
  have hEmpty : ∀ x : α, x ∉ (∅ : Set α) := Set.notMem_empty
  rw [Set.subset_def]
  intro x hx
  exact False.elim ((hEmpty x) hx)

/-- **Indirect Method (Proof by Contradiction)**: Assuming `¬ ((∅ : Set α) ⊆ E)` yields a
witness `x₀` with `x₀ ∈ (∅ : Set α) ∧ x₀ ∉ E`,
contradicting `x₀ ∉ (∅ : Set α)`. -/
theorem empty_subset_indirect {α : Type*} (E : Set α) : (∅ : Set α) ⊆ E := by
  have hEmpty : ∀ x : α, x ∉ (∅ : Set α) := Set.notMem_empty
  apply Classical.byContradiction
  intro hNotSubset
  have hWitness : ∃ x₀ : α, x₀ ∈ (∅ : Set α) ∧ x₀ ∉ E :=
    Set.not_subset.mp hNotSubset
  cases hWitness with
  | intro x₀ hx₀ =>
    have hx₀NotEmpty : x₀ ∉ (∅ : Set α) := hEmpty x₀
    exact hx₀NotEmpty hx₀.1

/-- The empty set is a subset of any set `E : Set α`. -/
theorem empty_subset {α : Type*} (E : Set α) : (∅ : Set α) ⊆ E :=
  empty_subset_direct E

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2.EmptySetSubset
