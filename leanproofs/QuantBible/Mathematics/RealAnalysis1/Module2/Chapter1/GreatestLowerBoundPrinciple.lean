-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.LeastUpperBoundPrinciple

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 1 - Basic Properties of Real Numbers
# Target: Lemma: The Greatest Lower Bound Principle
# Markdown Proof: [[Proof of Greatest Lower Bound Principle]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes the Greatest Lower Bound Principle: every non-empty set of real numbers
that is bounded below has a unique greatest lower bound.
-/
theorem greatest_lower_bound_principle
    (X : Set ℝ)
    (h_nonempty : X.Nonempty)
    (h_bdd : BddBelow X) :
    ∃! i : ℝ, IsGLB X i := by
  -- Milestone 1 (Existence): Form the reflected set `-X = { -x | x ∈ X }`.
  let negX : Set ℝ := { y : ℝ | ∃ x ∈ X, y = -x }
  have h_negX_nonempty : negX.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := h_nonempty
    exact ⟨-x₀, x₀, hx₀, rfl⟩
  have h_negX_bdd : BddAbove negX := by
    obtain ⟨m, hm⟩ := h_bdd
    refine ⟨-m, ?_⟩
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hy
    have h_mx : m ≤ x := hm hx
    linarith
  -- Milestone 2: Apply the Least Upper Bound Principle to `-X` and reflect back.
  obtain ⟨s, h_s_lub, _⟩ := least_upper_bound_principle negX h_negX_nonempty h_negX_bdd
  let i : ℝ := -s
  have h_i_lower : i ∈ lowerBounds X := by
    intro x hx
    have h_neg_mem : -x ∈ negX := ⟨x, hx, rfl⟩
    have h_le : -x ≤ s := h_s_lub.1 h_neg_mem
    linarith
  have h_i_greatest : ∀ i' ∈ lowerBounds X, i' ≤ i := by
    intro i' hi'
    have h_neg_upper : -i' ∈ upperBounds negX := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := hy
      have h_le : i' ≤ x := hi' hx
      linarith
    have h_s_le : s ≤ -i' := h_s_lub.2 h_neg_upper
    linarith
  have h_i_glb : IsGLB X i := ⟨h_i_lower, h_i_greatest⟩
  -- Milestone 3 (Uniqueness): Any two greatest lower bounds coincide by antisymmetry.
  refine ⟨i, h_i_glb, ?_⟩
  intro j h_j_glb
  have h_le₁ : j ≤ i := h_i_glb.2 h_j_glb.1
  have h_le₂ : i ≤ j := h_j_glb.2 h_i_glb.1
  exact le_antisymm h_le₁ h_le₂

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `greatest_lower_bound_principle` are jointly satisfiable
by a non-trivial bounded-below subset of `ℝ` (the open interval `(0, 1)`).
-/
lemma greatest_lower_bound_principle_witness :
    ∃ X : Set ℝ,
      X.Nonempty ∧
      BddBelow X ∧
      X.Nontrivial := by
  refine ⟨Set.Ioo (0 : ℝ) 3, ?_, ?_, ?_⟩
  · exact ⟨1, by norm_num, by norm_num⟩
  · refine ⟨0, ?_⟩
    intro x hx
    exact le_of_lt hx.1
  · refine ⟨1, ⟨by norm_num, by norm_num⟩, 2, ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.greatest_lower_bound_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms greatest_lower_bound_principle

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.greatest_lower_bound_principle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms greatest_lower_bound_principle_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1
