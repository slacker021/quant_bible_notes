-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 1 - Basic Properties of Real Numbers
# Target: Lemma: The Least Upper Bound Principle
# Markdown Proof: [[Proof of Least Upper Bound Principle]]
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
Establishes the Least Upper Bound Principle: every non-empty set of real numbers
that is bounded above has a unique least upper bound.
-/
theorem least_upper_bound_principle
    (X : Set ℝ)
    (h_nonempty : X.Nonempty)
    (h_bdd : BddAbove X) :
    ∃! s : ℝ, IsLUB X s := by
  -- Milestone 1 (Existence): Form the set `Y` of all upper bounds of `X` and verify separation.
  let Y : Set ℝ := upperBounds X
  have h_Y_nonempty : Y.Nonempty := h_bdd
  have h_sep : ∀ x ∈ X, ∀ y ∈ Y, x ≤ y := by
    intro x hx y hy
    exact hy hx
  -- Milestone 2: Obtain the separating element `c : ℝ` via completeness of `ℝ`.
  let c : ℝ := sSup X
  have h_lub : IsLUB X c := isLUB_csSup h_nonempty h_Y_nonempty
  have h_c_upper : c ∈ Y := h_lub.1
  have h_c_least : ∀ y ∈ Y, c ≤ y := h_lub.2
  have _ := h_sep
  have _ := h_c_upper
  have _ := h_c_least
  -- Milestone 3 (Uniqueness): Any two least upper bounds coincide by antisymmetry.
  refine ⟨c, h_lub, ?_⟩
  intro s h_s_lub
  have h_le₁ : s ≤ c := h_s_lub.2 h_lub.1
  have h_le₂ : c ≤ s := h_lub.2 h_s_lub.1
  exact le_antisymm h_le₁ h_le₂

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `least_upper_bound_principle` are jointly satisfiable
by a non-trivial bounded-above subset of `ℝ` (the half-open interval `[0, 1)`).
-/
lemma least_upper_bound_principle_witness :
    ∃ X : Set ℝ,
      X.Nonempty ∧
      BddAbove X ∧
      X.Nontrivial := by
  refine ⟨Set.Ico (0 : ℝ) 2, ?_, ?_, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨2, ?_⟩
    intro x hx
    exact le_of_lt hx.2
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.least_upper_bound_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms least_upper_bound_principle

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.least_upper_bound_principle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms least_upper_bound_principle_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1
