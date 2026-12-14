import Mathlib.Data.Set.Basic

set_option linter.style.header false

/-!
# Elementary Lemma of Set Complementation (Lemma 3: Double Complement)

Formalization of Lemma 3 from *Proof of Elementary Lemma of Set Complementation*:
for an ambient universal set `M : Set α` and an arbitrary subset `A : Set α`
with `A ⊆ M`, `M \ (M \ A) = A`, proved via mutual inclusion
(`Forward Inclusion` and `Reverse Inclusion`) and set extensionality.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2
namespace ComplementationLemma3DoubleComplement

/-- **Forward Inclusion**: Every element of `M \ (M \ A)` lies in `A`. -/
theorem double_complement_subset {α : Type*} (M A : Set α) :
    M \ (M \ A) ⊆ A := by
  rw [Set.subset_def]
  intro x hx
  have h17 : x ∈ M ∧ x ∉ M \ A :=
    (Iff.rfl : x ∈ M \ (M \ A) ↔ x ∈ M ∧ x ∉ M \ A).mp hx
  have h18 : ¬ (x ∈ M ∧ x ∉ A) := by
    intro h
    exact h17.2 ((Iff.rfl : x ∈ M \ A ↔ x ∈ M ∧ x ∉ A).mpr h)
  have h19 : x ∉ M ∨ x ∈ A := by
    cases not_and_or.mp h18 with
    | inl hxNotM => exact Or.inl hxNotM
    | inr hxNotNotA => exact Or.inr (not_not.mp hxNotNotA)
  have h20 : x ∈ A := by
    cases h19 with
    | inl hxNotM => exact False.elim (hxNotM h17.1)
    | inr hxA => exact hxA
  exact h20

/-- **Reverse Inclusion**: Given `A ⊆ M`, every element of `A` lies in `M \ (M \ A)`. -/
theorem subset_double_complement {α : Type*} (M A : Set α) (hAM : A ⊆ M) :
    A ⊆ M \ (M \ A) := by
  rw [Set.subset_def]
  intro x hxA
  have hxM : x ∈ M := hAM hxA
  have h22 : x ∉ M \ A := by
    intro hxDiff
    exact ((Iff.rfl : x ∈ M \ A ↔ x ∈ M ∧ x ∉ A).mp hxDiff).2 hxA
  have h23 : (x ∈ M ∧ x ∉ M \ A) ↔ x ∈ M \ (M \ A) := Iff.rfl
  exact h23.mp ⟨hxM, h22⟩

/-- **Lemma 3 (Double Complement)**:
For any ambient set `M : Set α` and subset `A : Set α` with `A ⊆ M`,
`M \ (M \ A) = A`. -/
theorem double_complement_eq {α : Type*} (M A : Set α) (hAM : A ⊆ M) :
    M \ (M \ A) = A :=
  Set.Subset.antisymm
    (double_complement_subset M A)
    (subset_double_complement M A hAM)

end ComplementationLemma3DoubleComplement
end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter2
