import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Elementary Lemma of Set Complementation (Lemma 2: Inclusion Reversal)

Formalization of `# Lemma 2` from *Proof of Elementary Lemma of Set Complementation*:
for an ambient universal set `M : Set α` and subsets `A B : Set α` with `A ⊆ M` and `B ⊆ M`,
`A ⊆ B ↔ M \ B ⊆ M \ A`, proved via `Necessity` (`A ⊆ B → M \ B ⊆ M \ A`)
and `Sufficiency` (`M \ B ⊆ M \ A → A ⊆ B`, using `A ⊆ M`).
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2
namespace ComplementationLemma2InclusionReversal

/-- **Necessity**: If `A ⊆ B`, then `M \ B ⊆ M \ A`. -/
theorem subset_complement_subset_of_subset {α : Type*} (M A B : Set α)
    (hAB : A ⊆ B) : M \ B ⊆ M \ A := by
  rw [Set.subset_def]
  intro x hx
  have h7 : x ∈ M ∧ x ∉ B :=
    (Iff.rfl : x ∈ M \ B ↔ x ∈ M ∧ x ∉ B).mp hx
  have hxNotA : x ∉ A := by
    intro h8
    have h9 : x ∈ B := hAB h8
    exact h7.2 h9
  have h10 : x ∈ M \ A :=
    (Iff.rfl : x ∈ M \ A ↔ x ∈ M ∧ x ∉ A).mpr ⟨h7.1, hxNotA⟩
  exact h10

/-- **Sufficiency**: Assuming `A ⊆ M`, if `M \ B ⊆ M \ A`, then `A ⊆ B`. -/
theorem subset_of_complement_subset {α : Type*} (M A B : Set α)
    (hAM : A ⊆ M) (hCompSub : M \ B ⊆ M \ A) : A ⊆ B := by
  rw [Set.subset_def]
  intro x hxA
  have hxM : x ∈ M := hAM hxA
  apply Classical.byContradiction
  intro h12
  have h13 : x ∈ M \ B :=
    (Iff.rfl : x ∈ M \ B ↔ x ∈ M ∧ x ∉ B).mpr ⟨hxM, h12⟩
  have h14 : x ∈ M \ A := hCompSub h13
  have hxNotA : x ∉ A :=
    ((Iff.rfl : x ∈ M \ A ↔ x ∈ M ∧ x ∉ A).mp h14).2
  exact hxNotA hxA

/-- **Lemma 2 (Inclusion Reversal under Set Complementation)**:
For an ambient universal set `M : Set α` and subsets `A B : Set α` (`A ⊆ M`, `B ⊆ M`),
`A ⊆ B ↔ M \ B ⊆ M \ A`. -/
theorem subset_iff_complement_subset {α : Type*} (M A B : Set α)
    (hAM : A ⊆ M) (_hBM : B ⊆ M) : A ⊆ B ↔ M \ B ⊆ M \ A :=
  ⟨subset_complement_subset_of_subset M A B, subset_of_complement_subset M A B hAM⟩

end ComplementationLemma2InclusionReversal
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2
