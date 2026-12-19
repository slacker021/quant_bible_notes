-- Zone 1: Targeted Imports
import Mathlib.Data.Set.Image

/-!
# Volume: Mathematics — Real Analysis 1
# Chapter: Module 1, Chapter 4 — Functions and Cardinality
# Target: Lemma 1: Monotonicity of Preimages
# Markdown Proof: [[Proof of Fundamental Boolean Properties of Preimages]]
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
Establishes monotonicity of preimages: if `A' ⊆ B'`, then `f ⁻¹' A' ⊆ f ⁻¹' B'`.
-/
theorem preimage_monotonicity
    {X Y : Type*}
    (f : X → Y)
    (A' B' : Set Y)
    (h_sub : A' ⊆ B') :
    f ⁻¹' A' ⊆ f ⁻¹' B' := by
  -- Milestone 1: Unpack preimage membership `x ∈ f ⁻¹' A'` as `f x ∈ A'`.
  intro x hx
  have h_fxA : f x ∈ A' := hx
  -- Milestone 2: Transfer membership via `A' ⊆ B'` to obtain `f x ∈ B'`.
  have h_fxB : f x ∈ B' := h_sub h_fxA
  -- Milestone 3: Conclude `x ∈ f ⁻¹' B'` by definition of preimage.
  exact h_fxB

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `preimage_monotonicity` are jointly satisfiable
by a non-constant mapping and non-empty subsets with `A' ⊂ B'`.
-/
lemma preimage_monotonicity_witness :
    ∃ (f : Int → Int) (A' B' : Set Int),
      A' ⊆ B' ∧
      (f ⁻¹' A').Nonempty ∧
      (∃ x₁ x₂ : Int, f x₁ ≠ f x₂) := by
  let f : Int → Int := fun n => n + 1
  let A' : Set Int := {1}
  let B' : Set Int := {1, 2}
  refine ⟨f, A', B', ?_, ?_, 0, 1, by decide⟩
  · intro y hy
    exact Or.inl hy
  · refine ⟨0, ?_⟩
    change f 0 ∈ A'
    exact Set.mem_singleton 1

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.preimage_monotonicity' does not depend on any axioms
-/
#guard_msgs in
#print axioms preimage_monotonicity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4.preimage_monotonicity_witness' does not depend on any axioms
-/
#guard_msgs in
#print axioms preimage_monotonicity_witness

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter4
