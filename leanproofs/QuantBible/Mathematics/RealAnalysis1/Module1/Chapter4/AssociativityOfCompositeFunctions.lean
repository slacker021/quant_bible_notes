-- Zone 1: Targeted Imports
import Mathlib.Logic.Function.Basic

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Theorem: Associativity of Composite Functions
# Markdown Proof: [[Proof of the Associative Property of Composite Functions]]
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
Establishes that function composition is associative: for any mappings
`f : X → Y`, `g : Y → Z`, and `h : Z → W`, the composite mappings
`h ∘ (g ∘ f)` and `(h ∘ g) ∘ f` are equal.
-/
theorem associativity_of_composite_functions
    {X Y Z W : Type*}
    (f : X → Y)
    (g : Y → Z)
    (h : Z → W) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  -- Milestone 1: Apply function extensionality to verify pointwise agreement on `X`.
  funext x
  -- Milestone 2: Unfold pointwise evaluation for both parenthesizations.
  calc
    (h ∘ (g ∘ f)) x = h ((g ∘ f) x) := rfl
    _ = h (g (f x)) := rfl
    _ = (h ∘ g) (f x) := rfl
    _ = ((h ∘ g) ∘ f) x := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the associativity theorem is realized by three concrete
non-constant mappings on `Int` with distinct outputs.
-/
lemma associativity_of_composite_functions_witness :
    ∃ (f g h : Int → Int),
      h ∘ (g ∘ f) = (h ∘ g) ∘ f ∧
      (∃ x₁ x₂ : Int, (h ∘ (g ∘ f)) x₁ ≠ (h ∘ (g ∘ f)) x₂) := by
  let f : Int → Int := fun x => x + 1
  let g : Int → Int := fun y => 2 * y
  let h : Int → Int := fun z => z - 3
  refine ⟨f, g, h, associativity_of_composite_functions f g h, 0, 1, ?_⟩
  decide

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.associativity_of_composite_functions' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms associativity_of_composite_functions

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.associativity_of_composite_functions_witness' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms associativity_of_composite_functions_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
