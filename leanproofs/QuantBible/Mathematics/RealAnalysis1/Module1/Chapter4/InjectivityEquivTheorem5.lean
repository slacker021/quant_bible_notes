-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Theorem 5: Subset Difference Preservation Implies Injectivity
# Markdown Proof: [[Proof of Equivalent Characterizations of Injectivity]]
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
Establishes implication `(5) → (1)` of the equivalent characterizations of
injectivity: if `B ⊆ A → f '' (A \ B) = f '' A \ f '' B` for all `A, B : Set X`,
then `f` is injective.
-/
theorem injectivity_equiv_theorem_5
    {X Y : Type*}
    (f : X → Y)
    (h_diff : ∀ A B : Set X, B ⊆ A → f '' (A \ B) = f '' A \ f '' B) :
    Function.Injective f := by
  intro x₁ x₂ h_fx
  -- Milestone 1: Proceed by contradiction assuming `x₁ ≠ x₂`.
  classical
  by_contra h_ne
  -- Milestone 2: Construct `A = {x₁, x₂}` and `B = {x₂}` with `B ⊆ A` and `A \ B = {x₁}`.
  let A : Set X := {x₁, x₂}
  let B : Set X := {x₂}
  have h_sub : B ⊆ A := by
    intro x hx
    exact Or.inr hx
  have h_diff_eq : A \ B = {x₁} := by
    ext x
    constructor
    · intro ⟨hxA, hxNotB⟩
      cases hxA with
      | inl hx1 => exact hx1
      | inr hx2 => exact False.elim (hxNotB hx2)
    · intro hx1
      have h_eq : x = x₁ := Set.mem_singleton_iff.mp hx1
      rw [h_eq]
      refine ⟨Or.inl rfl, ?_⟩
      intro hx2
      exact h_ne (Set.mem_singleton_iff.mp hx2)
  -- Milestone 3: Apply the assumed set-difference identity to `A` and `B`.
  have h_img_diff : f '' {x₁} = f '' A \ f '' B := by
    calc
      f '' {x₁} = f '' (A \ B) := by rw [h_diff_eq]
      _ = f '' A \ f '' B := h_diff A B h_sub
  -- Milestone 4: Derive a contradiction from `f x₁ ∈ f '' {x₁}` and `f x₁ = f x₂ ∈ f '' B`.
  have h_mem_lhs : f x₁ ∈ f '' {x₁} := ⟨x₁, Set.mem_singleton x₁, rfl⟩
  rw [h_img_diff] at h_mem_lhs
  have h_mem_B : f x₁ ∈ f '' B := ⟨x₂, Set.mem_singleton x₂, h_fx.symm⟩
  exact h_mem_lhs.2 h_mem_B

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premise of `injectivity_equiv_theorem_5` is satisfied by a
concrete non-constant mapping (`n ↦ n + 1` on `Int`).
-/
lemma injectivity_equiv_theorem_5_witness :
    ∃ (f : Int → Int),
      (∀ A B : Set Int, B ⊆ A → f '' (A \ B) = f '' A \ f '' B) ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  refine ⟨f, ?_, 0, 1, by decide⟩
  intro A B _h_sub
  ext y
  constructor
  · intro ⟨x, ⟨hxA, hxNotB⟩, hfx⟩
    refine ⟨⟨x, hxA, hfx⟩, ?_⟩
    intro ⟨x', hx'B, hfx'⟩
    have h_eq : x = x' := by
      have h_f : f x = f x' := hfx.trans hfx'.symm
      dsimp [f] at h_f
      omega
    rw [← h_eq] at hx'B
    exact hxNotB hx'B
  · intro ⟨⟨x, hxA, hfx⟩, hyNotB⟩
    refine ⟨x, ⟨hxA, ?_⟩, hfx⟩
    intro hxB
    exact hyNotB ⟨x, hxB, hfx⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_5

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_5_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_5_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
