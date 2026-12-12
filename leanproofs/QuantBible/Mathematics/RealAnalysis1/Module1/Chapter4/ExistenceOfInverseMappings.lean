import Mathlib.Logic.Function.Basic

set_option linter.style.header false

/-!
# Existence and Uniqueness of Inverse Mappings (Bijectivity Criterion)

Formalization of Proof 16 from Chapter 4 (Functions and Cardinality):
a mapping `f : X → Y` is bijective if and only if it admits a unique two-sided inverse
`g : Y → X` satisfying `g ∘ f = id` and `f ∘ g = id`.
-/

namespace QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.ExistenceOfInverseMappings

/-- If `f : X → Y` is bijective, then every `y : Y` admits a unique preimage `x : X` such that
`f x = y`. -/
theorem existsUnique_preimage {X Y : Type*} {f : X → Y} (hf : Function.Bijective f)
    (y : Y) : ∃! x : X, f x = y := by
  cases hf.surjective y with
  | intro x hx =>
    refine ⟨x, hx, fun x' hx' ↦ ?_⟩
    exact hf.injective (hx'.trans hx.symm)

/-- **Sufficiency (Existence of a Two-Sided Inverse):** If `f : X → Y` is bijective, then there
exists a mapping `g : Y → X` satisfying `g y = x ↔ f x = y` for all `y : Y` and `x : X`, as
well as `g ∘ f = id` and `f ∘ g = id`. -/
theorem exists_two_sided_inverse {X Y : Type*} {f : X → Y} (hf : Function.Bijective f) :
    ∃ g : Y → X,
      (∀ (y : Y) (x : X), g y = x ↔ f x = y) ∧ g ∘ f = id ∧ f ∘ g = id := by
  let g : Y → X := fun y ↦ Classical.choose (hf.surjective y)
  have hg_spec : ∀ y : Y, f (g y) = y := fun y ↦ Classical.choose_spec (hf.surjective y)
  have hg_iff : ∀ (y : Y) (x : X), g y = x ↔ f x = y := by
    intro y x
    constructor
    · intro h
      rw [← h]
      exact hg_spec y
    · intro h
      exact hf.injective ((hg_spec y).trans h.symm)
  refine ⟨g, hg_iff, ?_, ?_⟩
  · funext x
    exact (hg_iff (f x) x).mpr rfl
  · funext y
    exact hg_spec y

/-- **Uniqueness of the Inverse:** Any two two-sided inverse mappings `g₁ g₂ : Y → X` of
`f : X → Y` are equal. -/
theorem two_sided_inverse_unique {X Y : Type*} {f : X → Y} {g₁ g₂ : Y → X}
    (hg₁ : g₁ ∘ f = id ∧ f ∘ g₁ = id)
    (hg₂ : g₂ ∘ f = id ∧ f ∘ g₂ = id) : g₁ = g₂ := by
  funext y
  let x : X := g₂ y
  have hfx : f x = y := congrFun hg₂.2 y
  calc
    g₁ y = g₁ (f x) := congrArg g₁ hfx.symm
    _ = (g₁ ∘ f) x := rfl
    _ = id x := congrFun hg₁.1 x
    _ = g₂ y := rfl

/-- **Injectivity from a Left Inverse:** If `g ∘ f = id`, then `f` is injective. -/
theorem injective_of_left_inverse {X Y : Type*} {f : X → Y} {g : Y → X}
    (h : g ∘ f = id) : Function.Injective f := by
  intro x₁ x₂ hfx
  calc
    x₁ = id x₁ := rfl
    _ = (g ∘ f) x₁ := (congrFun h x₁).symm
    _ = g (f x₁) := rfl
    _ = g (f x₂) := congrArg g hfx
    _ = (g ∘ f) x₂ := rfl
    _ = id x₂ := congrFun h x₂
    _ = x₂ := rfl

/-- **Surjectivity from a Right Inverse:** If `f ∘ g = id`, then `f` is surjective. -/
theorem surjective_of_right_inverse {X Y : Type*} {f : X → Y} {g : Y → X}
    (h : f ∘ g = id) : Function.Surjective f := by
  intro y
  refine ⟨g y, ?_⟩
  calc
    f (g y) = (f ∘ g) y := rfl
    _ = id y := congrFun h y
    _ = y := rfl

/-- **Necessity of Bijectivity:** If `f : X → Y` admits a two-sided inverse `g : Y → X`, then
`f` is bijective. -/
theorem bijective_of_two_sided_inverse {X Y : Type*} {f : X → Y}
    (h : ∃ g : Y → X, g ∘ f = id ∧ f ∘ g = id) : Function.Bijective f := by
  cases h with
  | intro g hg =>
    exact ⟨injective_of_left_inverse hg.1, surjective_of_right_inverse hg.2⟩

/-- **Bijectivity Criterion (Existence and Uniqueness of Inverse Mappings):** A mapping
`f : X → Y` is bijective if and only if there exists a unique two-sided inverse mapping
`g : Y → X` satisfying `g ∘ f = id` and `f ∘ g = id`. -/
theorem bijective_iff_existsUnique_inverse {X Y : Type*} (f : X → Y) :
    Function.Bijective f ↔ ∃! g : Y → X, g ∘ f = id ∧ f ∘ g = id := by
  constructor
  · intro hf
    cases exists_two_sided_inverse hf with
    | intro g hg =>
      refine ⟨g, hg.2, fun g' hg' ↦ ?_⟩
      exact two_sided_inverse_unique hg' hg.2
  · intro ⟨g, hg, _⟩
    exact bijective_of_two_sided_inverse ⟨g, hg⟩

/-- Pointwise formulation of the bijectivity criterion: `f : X → Y` is bijective if and only if
there exists a unique mapping `g : Y → X` satisfying `∀ x : X, g (f x) = x` and
`∀ y : Y, f (g y) = y`. -/
theorem bijective_iff_existsUnique_inverse_pointwise {X Y : Type*} (f : X → Y) :
    Function.Bijective f ↔
      ∃! g : Y → X, (∀ x : X, g (f x) = x) ∧ (∀ y : Y, f (g y) = y) := by
  rw [bijective_iff_existsUnique_inverse]
  constructor
  · intro ⟨g, ⟨hleft, hright⟩, huniq⟩
    refine ⟨g, ⟨congrFun hleft, congrFun hright⟩, fun g' hg' ↦ ?_⟩
    exact huniq g' ⟨funext hg'.1, funext hg'.2⟩
  · intro ⟨g, ⟨hl, hr⟩, huniq⟩
    refine ⟨g, ⟨funext hl, funext hr⟩, fun g' hg' ↦ ?_⟩
    exact huniq g' ⟨congrFun hg'.1, congrFun hg'.2⟩

end QuantBibleProofs.Mathematics.RealAnalysis1.Module1.Chapter4.ExistenceOfInverseMappings
