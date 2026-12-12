import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Image

set_option linter.style.header false

/-!
# Properties of the Direct Image — Proposition 2 (Non-emptiness Preservation)

Formalizes Proposition 2 from `Proof of Properties of the Direct Image.md`:
for any mapping `f : X → Y` and subset `A : Set X`,
`A ≠ ∅ → f '' A ≠ ∅` (and equivalently `A.Nonempty → (f '' A).Nonempty`).
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp2Nonemptiness

/-- If `A` is nonempty, then its direct image `f '' A` under `f` is nonempty. -/
theorem directImage_nonempty {X Y : Type*} (f : X → Y) (A : Set X) (hA : A.Nonempty) :
    (f '' A).Nonempty :=
  Exists.elim hA fun x₀ hx₀ ↦
    have hy₀ : f x₀ ∈ f '' A := ⟨x₀, hx₀, rfl⟩
    ⟨f x₀, hy₀⟩

/-- Proposition 2 (Non-emptiness Preservation): For any mapping `f : X → Y`
and subset `A : Set X`, if `A ≠ ∅`, then its direct image satisfies `f '' A ≠ ∅`. -/
theorem directImage_ne_empty {X Y : Type*} (f : X → Y) (A : Set X) (hA : A ≠ ∅) :
    f '' A ≠ ∅ := by
  have hA_nonempty : A.Nonempty :=
    Classical.byContradiction fun h_not_nonempty ↦
      hA (Set.ext fun x ↦ ⟨fun hx ↦ h_not_nonempty ⟨x, hx⟩, False.elim⟩)
  have h_img_nonempty : (f '' A).Nonempty := directImage_nonempty f A hA_nonempty
  intro h_empty
  exact Exists.elim h_img_nonempty fun _ hy₀ ↦ by
    rw [h_empty] at hy₀
    exact hy₀

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp2Nonemptiness
