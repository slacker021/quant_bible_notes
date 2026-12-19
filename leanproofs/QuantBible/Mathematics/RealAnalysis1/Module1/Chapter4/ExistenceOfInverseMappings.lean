-- Zone 1: Targeted Imports
import Mathlib.Logic.Function.Basic

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Theorem: Existence and Uniqueness of Inverse Mappings
# Markdown Proof: [[Proof of the Existence of Inverse Mappings]]
# Primary Source: Vladimir A. Zorich, *Mathematical Analysis I*, 2nd ed., 2015,
  Chapter 1, Section 1.3 (ISBN: 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a mapping `f : X → Y` is bijective if and only if there exists
a unique two-sided inverse mapping `g : Y → X` satisfying `g ∘ f = id` and
`f ∘ g = id`.
-/
theorem existence_of_inverse_mappings
    {X Y : Type*}
    (f : X → Y) :
    Function.Bijective f ↔ ∃! g : Y → X, g ∘ f = id ∧ f ∘ g = id := by
  constructor
  · -- Sufficiency (Existence and Uniqueness of a Two-Sided Inverse)
    intro h_bij
    obtain ⟨h_inj, h_surj⟩ := h_bij
    -- Milestone 1: Construct the candidate inverse `g : Y → X` via surjectivity.
    have h_exists_g : ∃ g : Y → X, ∀ y : Y, f (g y) = y := by
      classical
      refine ⟨fun y => Classical.choose (h_surj y), fun y => ?_⟩
      exact Classical.choose_spec (h_surj y)
    obtain ⟨g, h_fg_pt⟩ := h_exists_g
    -- Milestone 2: Establish the right-inverse identity `f ∘ g = id`.
    have h_right : f ∘ g = id := by
      funext y
      exact h_fg_pt y
    -- Milestone 3: Establish the left-inverse identity `g ∘ f = id` via injectivity.
    have h_left : g ∘ f = id := by
      funext x
      have h_eq : f (g (f x)) = f x := h_fg_pt (f x)
      exact h_inj h_eq
    refine ⟨g, ⟨h_left, h_right⟩, ?_⟩
    -- Milestone 4: Prove uniqueness of the two-sided inverse.
    intro g' h_g'
    obtain ⟨h_g'_left, _⟩ := h_g'
    funext y
    calc
      g' y = g' (f (g y)) := by rw [h_fg_pt y]
      _ = (g' ∘ f) (g y) := rfl
      _ = id (g y) := by rw [h_g'_left]
      _ = g y := rfl
  · -- Necessity of Bijectivity
    intro h_uniq
    obtain ⟨g, ⟨h_left, h_right⟩, _⟩ := h_uniq
    constructor
    · -- Milestone 5: Establish injectivity from the left-inverse identity.
      intro x₁ x₂ h_fx
      calc
        x₁ = id x₁ := rfl
        _ = (g ∘ f) x₁ := by rw [h_left]
        _ = g (f x₁) := rfl
        _ = g (f x₂) := by rw [h_fx]
        _ = (g ∘ f) x₂ := rfl
        _ = id x₂ := by rw [h_left]
        _ = x₂ := rfl
    · -- Milestone 6: Establish surjectivity from the right-inverse identity.
      intro y
      refine ⟨g y, ?_⟩
      calc
        f (g y) = (f ∘ g) y := rfl
        _ = id y := by rw [h_right]
        _ = y := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the bijectivity characterization is realized by a concrete
non-constant bijection (`n ↦ n + 1` on `Int`) with a non-empty domain.
-/
lemma existence_of_inverse_mappings_witness :
    ∃ (f : Int → Int),
      Function.Bijective f ∧
      (∃! g : Int → Int, g ∘ f = id ∧ f ∘ g = id) ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  have h_bij : Function.Bijective f := by
    constructor
    · intro x₁ x₂ h_eq
      dsimp [f] at h_eq
      omega
    · intro y
      refine ⟨y - 1, ?_⟩
      dsimp [f]
      omega
  refine ⟨f, h_bij, (existence_of_inverse_mappings f).mp h_bij, 0, 1, ?_⟩
  decide

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.existence_of_inverse_mappings' depends on axioms: [Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_inverse_mappings

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.existence_of_inverse_mappings_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_inverse_mappings_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
