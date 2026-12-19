-- Zone 1: Targeted Imports (Granular Mathlib modules only)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 4 (Continuity)
# Chapter: Chapter 2 — Algebraic and Order Properties of Continuity
# Target: Theorem: Local Neighborhood Invariance of Sign
# Markdown Proof: [[Proof of Local Neighborhood Invariance of Sign]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4
  (ISBN: 978-0070542358).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Lean signature explicitly states sign preservation via the two implications
  `(0 < f a → 0 < f x) ∧ (f a < 0 → f x < 0)` alongside the uniform lower bound
  `c ≤ |f x|` on `E ∩ (a - δ₀, a + δ₀)`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes local neighborhood invariance of sign and uniform boundedness away from zero:
if `f : ℝ → ℝ` is ε-δ continuous at `a ∈ E` and `f a ≠ 0`, then there exist `δ₀ > 0` and
`c > 0` such that for every `x ∈ E` with `|x - a| < δ₀`, the value `f x` has the same strict
sign as `f a` and satisfies `c ≤ |f x|`.
-/
theorem local_neighborhood_invariance_of_sign
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ E)
    (h_cont : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε)
    (h_ne : f a ≠ 0) :
    ∃ δ₀ > 0, ∃ c > 0, ∀ x ∈ E, |x - a| < δ₀ →
      ((0 < f a → 0 < f x) ∧ (f a < 0 → f x < 0)) ∧ c ≤ |f x| := by
  -- The premise `a ∈ E` is retained for 1-to-1 fidelity with the Markdown statement block.
  have _ := ha
  -- Milestone 1: Construct the explicit positive tolerance `ε₀ := |f a| / 2`.
  have h_abs_pos : 0 < |f a| := abs_pos.mpr h_ne
  let ε₀ : ℝ := |f a| / 2
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    linarith
  -- Milestone 2: Extract `δ₀ > 0` from ε-δ continuity at `a` using tolerance `ε₀`.
  obtain ⟨δ₀, hδ₀_pos, h_bound⟩ := h_cont ε₀ hε₀_pos
  -- Set the uniform lower bound `c := |f a| / 2`.
  refine ⟨δ₀, hδ₀_pos, ε₀, hε₀_pos, ?_⟩
  intro x hxE h_x_dist
  have h_fx_dist : |f x - f a| < |f a| / 2 := h_bound x hxE h_x_dist
  rcases lt_or_gt_of_ne h_ne with h_neg | h_pos
  · -- Case 2: `f a < 0`, so `|f a| = -f a`.
    have h_abs_eq : |f a| = -f a := abs_of_neg h_neg
    rw [h_abs_eq] at h_fx_dist
    have h_pair := abs_lt.mp h_fx_dist
    have h_upper : f x < f a / 2 := by linarith [h_pair.2]
    have h_fx_neg : f x < 0 := by linarith
    have h_abs_fx : |f x| = -f x := abs_of_neg h_fx_neg
    refine ⟨⟨fun h_contra => by linarith, fun _ => h_fx_neg⟩, ?_⟩
    dsimp [ε₀]
    rw [h_abs_eq, h_abs_fx]
    linarith
  · -- Case 1: `f a > 0`, so `|f a| = f a`.
    have h_abs_eq : |f a| = f a := abs_of_pos h_pos
    rw [h_abs_eq] at h_fx_dist
    have h_pair := abs_lt.mp h_fx_dist
    have h_lower : f a / 2 < f x := by linarith [h_pair.1]
    have h_fx_pos : 0 < f x := by linarith
    have h_abs_fx : |f x| = f x := abs_of_pos h_fx_pos
    refine ⟨⟨fun _ => h_fx_pos, fun h_contra => by linarith⟩, ?_⟩
    dsimp [ε₀]
    rw [h_abs_eq, h_abs_fx]
    linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all parameters and premises of `local_neighborhood_invariance_of_sign` are
jointly satisfiable by the non-constant shifted identity `f x = x + 1` on `Set.univ` at
`a = 0`.
-/
lemma local_neighborhood_invariance_of_sign_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      a ∈ E ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ∧
      f a ≠ 0 := by
  refine ⟨Set.univ, fun x => x + 1, 0, Set.mem_univ 0, ⟨0, Set.mem_univ 0⟩, ?_, ?_, ?_⟩
  · refine ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, ?_⟩
    norm_num
  · intro ε hε
    refine ⟨ε, hε, fun x _ hx => ?_⟩
    have h_eq : |(x + 1) - (0 + 1)| = |x - 0| := by
      congr 1
      linarith
    rw [h_eq]
    exact hx
  · norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.local_neighborhood_invariance_of_sign' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_neighborhood_invariance_of_sign

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.local_neighborhood_invariance_of_sign_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_neighborhood_invariance_of_sign_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
