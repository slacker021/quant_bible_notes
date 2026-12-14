import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Prod

set_option linter.style.header false

/-!
# Empty Product Identity

Formalization of the Empty Product Identity for arbitrary sets `X : Set α` and `Y : Set β`:
- **Sufficiency**: `(X = ∅ ∨ Y = ∅) → X ×ˢ Y = ∅` via contradiction and De Morgan's law.
- **Necessity**: `X ×ˢ Y = ∅ → (X = ∅ ∨ Y = ∅)` via contrapositive, De Morgan's law, and
  witness construction.
- **Equivalence**: `X ×ˢ Y = ∅ ↔ X = ∅ ∨ Y = ∅`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3.EmptyProductIdentity

/-- **Sufficiency**: If `X = ∅` or `Y = ∅`, then `X ×ˢ Y = ∅`, proved by contradiction. -/
theorem empty_product_sufficiency
    {α β : Type*} (X : Set α) (Y : Set β)
    (h : X = ∅ ∨ Y = ∅) :
    X ×ˢ Y = ∅ := by
  apply Classical.byContradiction
  intro hProdNe
  have hProdNonempty : (X ×ˢ Y).Nonempty := Set.nonempty_iff_ne_empty.mpr hProdNe
  rcases hProdNonempty with ⟨⟨x₀, y₀⟩, hz₀⟩
  have hMem : x₀ ∈ X ∧ y₀ ∈ Y := Set.mem_prod.mp hz₀
  have hXNe : X ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x₀, hMem.1⟩
  have hYNe : Y ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨y₀, hMem.2⟩
  have hBothNe : X ≠ ∅ ∧ Y ≠ ∅ := ⟨hXNe, hYNe⟩
  have hNotOr : ¬(X = ∅ ∨ Y = ∅) := not_or.mpr hBothNe
  exact hNotOr h

/-- **Necessity**: If `X ×ˢ Y = ∅`, then `X = ∅` or `Y = ∅`,
proved via its contrapositive. -/
theorem empty_product_necessity
    {α β : Type*} (X : Set α) (Y : Set β)
    (h : X ×ˢ Y = ∅) :
    X = ∅ ∨ Y = ∅ := by
  have hContrapositive : ¬(X = ∅ ∨ Y = ∅) → X ×ˢ Y ≠ ∅ := by
    intro hNotOr
    have hBothNe : X ≠ ∅ ∧ Y ≠ ∅ := not_or.mp hNotOr
    have hXNonempty : X.Nonempty := Set.nonempty_iff_ne_empty.mpr hBothNe.1
    have hYNonempty : Y.Nonempty := Set.nonempty_iff_ne_empty.mpr hBothNe.2
    rcases hXNonempty with ⟨x₀, hx₀⟩
    rcases hYNonempty with ⟨y₀, hy₀⟩
    have hPairMem : (x₀, y₀) ∈ X ×ˢ Y := Set.mem_prod.mpr ⟨hx₀, hy₀⟩
    exact Set.nonempty_iff_ne_empty.mp ⟨(x₀, y₀), hPairMem⟩
  apply Classical.byContradiction
  intro hNotOr
  exact hContrapositive hNotOr h

/-- **Theorem (Empty Product Identity)**: For arbitrary sets `X : Set α` and `Y : Set β`,
`X ×ˢ Y = ∅ ↔ X = ∅ ∨ Y = ∅`. -/
theorem empty_product_identity
    {α β : Type*} (X : Set α) (Y : Set β) :
    X ×ˢ Y = ∅ ↔ X = ∅ ∨ Y = ∅ :=
  ⟨empty_product_necessity X Y, empty_product_sufficiency X Y⟩

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter3.EmptyProductIdentity

