import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Prod

set_option linter.style.header false

/-!
# Inclusion of Cartesian Products

Formalization of the Inclusion of Cartesian Products for sets `A X : Set α` and `B Y : Set β`:
- **Forward Direction**: `(A ⊆ X ∧ B ⊆ Y) → A ×ˢ B ⊆ X ×ˢ Y`.
- **Reverse Direction**: Under `A ≠ ∅` and `B ≠ ∅`,
  `A ×ˢ B ⊆ X ×ˢ Y → (A ⊆ X ∧ B ⊆ Y)`.
- **Equivalence**: Under `A ≠ ∅` and `B ≠ ∅`,
  `A ×ˢ B ⊆ X ×ˢ Y ↔ (A ⊆ X ∧ B ⊆ Y)`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3.InclusionOfCartesianProducts

/-- **Forward Direction**: If `A ⊆ X` and `B ⊆ Y`, then `A ×ˢ B ⊆ X ×ˢ Y`. -/
theorem inclusion_of_cartesian_products_forward
    {α β : Type*} (A X : Set α) (B Y : Set β)
    (h : A ⊆ X ∧ B ⊆ Y) :
    A ×ˢ B ⊆ X ×ˢ Y := by
  intro z hz
  rcases z with ⟨a, b⟩
  have hMemAB : a ∈ A ∧ b ∈ B := Set.mem_prod.mp hz
  have haX : a ∈ X := h.1 hMemAB.1
  have hbY : b ∈ Y := h.2 hMemAB.2
  have hMemXY : a ∈ X ∧ b ∈ Y := ⟨haX, hbY⟩
  exact Set.mem_prod.mpr hMemXY

/-- **Reverse Direction**: Under `A ≠ ∅` and `B ≠ ∅`, if `A ×ˢ B ⊆ X ×ˢ Y`,
then `A ⊆ X` and `B ⊆ Y`. -/
theorem inclusion_of_cartesian_products_reverse
    {α β : Type*} (A X : Set α) (B Y : Set β)
    (hA : A ≠ ∅) (hB : B ≠ ∅)
    (h : A ×ˢ B ⊆ X ×ˢ Y) :
    A ⊆ X ∧ B ⊆ Y := by
  have hAX : A ⊆ X := by
    intro a ha
    have hBNonempty : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hB
    rcases hBNonempty with ⟨b₀, hb₀⟩
    have hPairAB : (a, b₀) ∈ A ×ˢ B := Set.mem_prod.mpr ⟨ha, hb₀⟩
    have hPairXY : (a, b₀) ∈ X ×ˢ Y := h hPairAB
    exact (Set.mem_prod.mp hPairXY).1
  have hBY : B ⊆ Y := by
    intro b hb
    have hANonempty : A.Nonempty := Set.nonempty_iff_ne_empty.mpr hA
    rcases hANonempty with ⟨a₀, ha₀⟩
    have hPairAB : (a₀, b) ∈ A ×ˢ B := Set.mem_prod.mpr ⟨ha₀, hb⟩
    have hPairXY : (a₀, b) ∈ X ×ˢ Y := h hPairAB
    exact (Set.mem_prod.mp hPairXY).2
  exact ⟨hAX, hBY⟩

/-- **Theorem (Inclusion of Cartesian Products)**: For sets `A X : Set α` and `B Y : Set β`
with `A ≠ ∅` and `B ≠ ∅`, `A ×ˢ B ⊆ X ×ˢ Y ↔ A ⊆ X ∧ B ⊆ Y`. -/
theorem inclusion_of_cartesian_products
    {α β : Type*} (A X : Set α) (B Y : Set β)
    (hA : A ≠ ∅) (hB : B ≠ ∅) :
    A ×ˢ B ⊆ X ×ˢ Y ↔ A ⊆ X ∧ B ⊆ Y :=
  ⟨inclusion_of_cartesian_products_reverse A X B Y hA hB,
    inclusion_of_cartesian_products_forward A X B Y⟩

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3.InclusionOfCartesianProducts

