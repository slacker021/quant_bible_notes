-- Zone 1: Targeted Imports (Granular Mathlib modules only)
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 4 (Continuity)
# Chapter: Chapter 1 — Basic Definition of Continuity
# Target: Theorem: The Two-Sided Equivalence Principle
# Markdown Proof: [[Proof of the Two-Sided Equivalence Principle]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4
  (ISBN: 978-0070542358).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the two-sided equivalence principle for pointwise continuity at an interior point:
for `E : Set ℝ`, `f : ℝ → ℝ`, and `a : ℝ` with an open interval `(a - η, a + η) ⊆ E` for some
`η > 0`, the function `f` is ε-δ continuous at `a` on `E` if and only if `f` is simultaneously
left-continuous and right-continuous at `a` on `E`.
-/
theorem two_sided_equivalence_principle
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (h_int : ∃ η > 0, Set.Ioo (a - η) (a + η) ⊆ E) :
    (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, a - δ < x ∧ x ≤ a → |f x - f a| < ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, a ≤ x ∧ x < a + δ → |f x - f a| < ε) := by
  obtain ⟨η, hη, h_sub⟩ := h_int
  -- Interior point witness confirms `a ∈ E`.
  have _ha_mem : a ∈ E := h_sub ⟨by linarith, by linarith⟩
  constructor
  · -- Necessity: continuity implies both left-continuity and right-continuity.
    intro h_cont
    constructor
    · -- Left-continuity at `a` on `E`.
      intro ε hε
      obtain ⟨δ, hδ, h_bound⟩ := h_cont ε hε
      have hδ₀_pos : 0 < min δ η := lt_min hδ hη
      refine ⟨min δ η, hδ₀_pos, ?_⟩
      intro x hxE ⟨hl, hr⟩
      have h_dist : |x - a| < δ := by
        have h_abs : |x - a| = a - x := by
          rw [abs_of_nonpos (by linarith), neg_sub]
        calc
          |x - a| = a - x := h_abs
          _ < min δ η := by linarith
          _ ≤ δ := min_le_left δ η
      exact h_bound x hxE h_dist
    · -- Right-continuity at `a` on `E`.
      intro ε hε
      obtain ⟨δ, hδ, h_bound⟩ := h_cont ε hε
      have hδ₀_pos : 0 < min δ η := lt_min hδ hη
      refine ⟨min δ η, hδ₀_pos, ?_⟩
      intro x hxE ⟨hl, hr⟩
      have h_dist : |x - a| < δ := by
        have h_abs : |x - a| = x - a := abs_of_nonneg (by linarith)
        calc
          |x - a| = x - a := h_abs
          _ < min δ η := by linarith
          _ ≤ δ := min_le_left δ η
      exact h_bound x hxE h_dist
  · -- Sufficiency: simultaneous left- and right-continuity imply continuity.
    rintro ⟨h_left, h_right⟩ ε hε
    obtain ⟨δ₁, hδ₁, h_bound₁⟩ := h_left ε hε
    obtain ⟨δ₂, hδ₂, h_bound₂⟩ := h_right ε hε
    let δ : ℝ := min δ₁ (min δ₂ η)
    have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min hδ₂ hη)
    have hδ_le₁ : δ ≤ δ₁ := min_le_left δ₁ (min δ₂ η)
    have hδ_le₂ : δ ≤ δ₂ := le_trans (min_le_right δ₁ (min δ₂ η)) (min_le_left δ₂ η)
    refine ⟨δ, hδ_pos, ?_⟩
    intro x hxE h_abs
    have h_pair : a - δ < x ∧ x < a + δ := by
      have h_lt := abs_lt.mp h_abs
      exact ⟨by linarith, by linarith⟩
    rcases le_total x a with hx_le | ha_le
    · -- Left overlapping interval: `a - δ < x ≤ a`.
      exact h_bound₁ x hxE ⟨by linarith, hx_le⟩
    · -- Right overlapping interval: `a ≤ x < a + δ`.
      exact h_bound₂ x hxE ⟨ha_le, by linarith⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all parameters and premises of `two_sided_equivalence_principle` are jointly
satisfiable by the non-constant identity function on `Set.univ` at `a = 0`, where continuity
holds through the two-sided equivalence.
-/
lemma two_sided_equivalence_principle_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      (∃ η > 0, Set.Ioo (a - η) (a + η) ⊆ E) ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) := by
  refine ⟨Set.univ, fun x => x, 0, ?_, ?_, ?_, ?_⟩
  · exact ⟨1, by norm_num, fun _ _ => Set.mem_univ _⟩
  · exact ⟨0, Set.mem_univ 0⟩
  · refine ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, ?_⟩
    norm_num
  · have h_int : ∃ η > 0, Set.Ioo ((0 : ℝ) - η) (0 + η) ⊆ Set.univ :=
      ⟨1, by norm_num, fun _ _ => Set.mem_univ _⟩
    rw [two_sided_equivalence_principle Set.univ (fun x => x) 0 h_int]
    constructor
    · intro ε hε
      refine ⟨ε, hε, fun x _ ⟨hl, hr⟩ => ?_⟩
      rw [sub_zero, abs_of_nonpos hr]
      linarith
    · intro ε hε
      refine ⟨ε, hε, fun x _ ⟨hl, hr⟩ => ?_⟩
      rw [sub_zero, abs_of_nonneg hl]
      linarith

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.two_sided_equivalence_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_sided_equivalence_principle

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.two_sided_equivalence_principle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_sided_equivalence_principle_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1
