-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.DirectImageProp1Monotonicity

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Theorem 4: Disjointness Preservation Implies Subset Difference Preservation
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
Establishes implication `(4) → (5)` of the equivalent characterizations of
injectivity: if `U ∩ V = ∅ → f '' U ∩ f '' V = ∅` for all `U, V : Set X`, then
`B ⊆ A → f '' (A \ B) = f '' A \ f '' B` for all `A, B : Set X`.
-/
theorem injectivity_equiv_theorem_4
    {X Y : Type*}
    (f : X → Y)
    (h_disj : ∀ U V : Set X, U ∩ V = ∅ → f '' U ∩ f '' V = ∅) :
    ∀ A B : Set X, B ⊆ A → f '' (A \ B) = f '' A \ f '' B := by
  intro A B _h_sub
  -- Milestone 1: Establish disjointness of `f '' (A \ B)` and `f '' B`.
  have h_diff_disj : (A \ B) ∩ B = ∅ := Set.sdiff_inter_self
  have h_img_disj : f '' (A \ B) ∩ f '' B = ∅ := h_disj (A \ B) B h_diff_disj
  -- Milestone 2: Forward inclusion `f '' (A \ B) ⊆ f '' A \ f '' B`.
  have h_sub_A : f '' (A \ B) ⊆ f '' A :=
    direct_image_monotonicity f (A \ B) A Set.sdiff_subset
  have h_fwd : f '' (A \ B) ⊆ f '' A \ f '' B := by
    intro y hy
    refine ⟨h_sub_A hy, ?_⟩
    intro hyB
    have h_mem_empty : y ∈ (∅ : Set Y) := by
      rw [← h_img_disj]
      exact ⟨hy, hyB⟩
    exact h_mem_empty
  -- Milestone 3: Reverse inclusion `f '' A \ f '' B ⊆ f '' (A \ B)`.
  have h_rev : f '' A \ f '' B ⊆ f '' (A \ B) := by
    intro y hy
    obtain ⟨hyA, hyNotB⟩ := hy
    obtain ⟨x, hxA, hfx⟩ := hyA
    have hxNotB : x ∉ B := by
      intro hxB
      exact hyNotB ⟨x, hxB, hfx⟩
    exact ⟨x, ⟨hxA, hxNotB⟩, hfx⟩
  -- Milestone 4: Combine mutual inclusions via extensionality.
  exact Set.Subset.antisymm h_fwd h_rev

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premise of `injectivity_equiv_theorem_4` is satisfied by a
concrete non-constant mapping (`n ↦ n + 1` on `Int`).
-/
lemma injectivity_equiv_theorem_4_witness :
    ∃ (f : Int → Int),
      (∀ U V : Set Int, U ∩ V = ∅ → f '' U ∩ f '' V = ∅) ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  refine ⟨f, ?_, 0, 1, by decide⟩
  intro U V h_uv
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  intro ⟨⟨x₁, hx₁U, hfx₁⟩, ⟨x₂, hx₂V, hfx₂⟩⟩
  have h_eq : x₁ = x₂ := by
    have h_f : f x₁ = f x₂ := hfx₁.trans hfx₂.symm
    dsimp [f] at h_f
    omega
  rw [← h_eq] at hx₂V
  have h_mem : x₁ ∈ (∅ : Set Int) := by
    rw [← h_uv]
    exact ⟨hx₁U, hx₂V⟩
  exact h_mem

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_4

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.injectivity_equiv_theorem_4_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injectivity_equiv_theorem_4_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
