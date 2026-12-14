import Mathlib.Logic.Function.Basic

set_option linter.style.header false

/-!
# Associativity of Composite Functions

Formalization of the associative property of function composition: for arbitrary types
`X`, `Y`, `Z`, `W` and mappings `f : X → Y`, `g : Y → Z`, and `h : Z → W`,
`h ∘ (g ∘ f) = (h ∘ g) ∘ f`.

## Proof Structure

1. **Domain and Codomain Agreement:** Both `h ∘ (g ∘ f)` and `(h ∘ g) ∘ f` are well-defined
   mappings `X → W` via intermediate compositions `g ∘ f : X → Z` and `h ∘ g : Y → W`.
2. **Empty-Domain Boundary Case:** If `X` is empty (including when any of `Y`, `Z`, or `W` is
   empty, which forces `X` to be empty via total mappings `f`, `g`, `h`), pointwise agreement
   holds vacuously.
3. **Pointwise Evaluation and Extensionality:** For any `x : X`, both compositions evaluate to
   `h (g (f x))`, so function extensionality yields `h ∘ (g ∘ f) = (h ∘ g) ∘ f`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4

namespace AssociativityOfCompositeFunctions

/-- If any of `Y`, `Z`, or `W` is empty, the total functions `f : X → Y`, `g : Y → Z`, and
`h : Z → W` force the domain `X` to be empty. -/
theorem empty_domain_of_empty_codomain {X Y Z W : Type*}
    (f : X → Y) (g : Y → Z) (h : Z → W)
    (hEmpty : ¬ Nonempty Y ∨ ¬ Nonempty Z ∨ ¬ Nonempty W) :
    ¬ Nonempty X := fun ⟨x⟩ ↦
  match hEmpty with
  | Or.inl hY => hY ⟨f x⟩
  | Or.inr (Or.inl hZ) => hZ ⟨g (f x)⟩
  | Or.inr (Or.inr hW) => hW ⟨h (g (f x))⟩

/-- When the domain `X` is empty, `h ∘ (g ∘ f)` and `(h ∘ g) ∘ f` agree vacuously. -/
theorem comp_assoc_of_empty {X Y Z W : Type*}
    (f : X → Y) (g : Y → Z) (h : Z → W) (hEmpty : ¬ Nonempty X) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f :=
  funext fun x ↦ False.elim (hEmpty ⟨x⟩)

/-- Pointwise evaluation at `x : X` reduces both `h ∘ (g ∘ f)` and `(h ∘ g) ∘ f` to
`h (g (f x))`. -/
theorem comp_assoc_apply {X Y Z W : Type*}
    (f : X → Y) (g : Y → Z) (h : Z → W) (x : X) :
    (h ∘ (g ∘ f)) x = ((h ∘ g) ∘ f) x :=
  calc
    (h ∘ (g ∘ f)) x = h ((g ∘ f) x) := rfl
    _ = h (g (f x)) := rfl
    _ = (h ∘ g) (f x) := rfl
    _ = ((h ∘ g) ∘ f) x := rfl

/-- Function composition is associative: for any functions `f : X → Y`, `g : Y → Z`, and
`h : Z → W`, we have `h ∘ (g ∘ f) = (h ∘ g) ∘ f`. -/
theorem comp_assoc {X Y Z W : Type*}
    (f : X → Y) (g : Y → Z) (h : Z → W) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f :=
  let gf : X → Z := g ∘ f
  let hg : Y → W := h ∘ g
  let lhs : X → W := h ∘ gf
  let rhs : X → W := hg ∘ f
  show lhs = rhs from
    match Classical.em (Nonempty X) with
    | Or.inr hEmpty => comp_assoc_of_empty f g h hEmpty
    | Or.inl _ => funext fun x ↦ comp_assoc_apply f g h x

end AssociativityOfCompositeFunctions

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4
