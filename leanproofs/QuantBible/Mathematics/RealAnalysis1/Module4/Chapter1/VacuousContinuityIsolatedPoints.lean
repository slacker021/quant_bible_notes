import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 1
# Target: Theorem: Vacuous Continuity at Isolated Domain Points
# Markdown Proof: [[Proof of the Vacuous Continuity at Isolated Domain Points]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 9 (Continuity), Section 9.4
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The isolated point hypothesis `a ∈ E \ E'` is expressed in its equivalent metric form
  `a ∈ E ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ E, |x - a| < δ₀ → x = a`.
  The function `f : E → ℝ` is represented as a total function `f : ℝ → ℝ` constrained to `E`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- No novel definitions are required; canonical Mathlib types are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that the absolute difference of a real number with itself is zero.
-/
private lemma abs_self_sub_eq_zero (y : ℝ) : |y - y| = 0 := by
  rw [sub_self, abs_zero]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that every real-valued function on a subset `E ⊆ ℝ` is continuous at any
isolated point `a ∈ E` in the metric `ε`-`δ` sense.
-/
theorem vacuous_continuity_at_isolated_point
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (h_mem : a ∈ E)
    (h_isolated : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ E, |x - a| < δ₀ → x = a) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε := by
  -- Milestone 1: Record membership of `a` in `E` and extract the isolation radius `δ₀ > 0`.
  have _ : a ∈ E := h_mem
  obtain ⟨δ₀, h_δ₀_pos, h_unique⟩ := h_isolated
  -- Milestone 2: Fix an arbitrary tolerance `ε > 0` and choose `δ := δ₀`.
  intro ε h_ε_pos
  refine ⟨δ₀, h_δ₀_pos, ?_⟩
  -- Milestone 3: Any `x ∈ E` within distance `δ₀` of `a` must equal `a`.
  intro x hx h_dist
  have h_eq : x = a := h_unique x hx h_dist
  -- Milestone 4: Evaluate the functional deviation at `x = a`.
  calc
    |f x - f a| = |f a - f a| := by rw [h_eq]
    _ = 0 := abs_self_sub_eq_zero (f a)
    _ < ε := h_ε_pos

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `vacuous_continuity_at_isolated_point` are jointly satisfiable
by a non-constant function on a non-empty, nontrivial domain containing an isolated point.
-/
lemma vacuous_continuity_at_isolated_point_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      a ∈ E ∧
      (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ E, |x - a| < δ₀ → x = a) ∧
      E.Nonempty ∧
      E.Nontrivial ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨{0, 1}, id, 0, ?_, ?_, ?_, ?_, ?_⟩
  · exact Or.inl rfl
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx h_dist
    rcases hx with rfl | rfl
    · rfl
    · norm_num at h_dist
  · exact ⟨0, Or.inl rfl⟩
  · refine ⟨0, Or.inl rfl, 1, Or.inr rfl, ?_⟩
    norm_num
  · refine ⟨0, Or.inl rfl, 1, Or.inr rfl, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.vacuous_continuity_at_isolated_point' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vacuous_continuity_at_isolated_point

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.vacuous_continuity_at_isolated_point_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vacuous_continuity_at_isolated_point_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
