-- Audit file imports the primary module and minimal algebraic tactics
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.LocalNeighborhoodBoundedness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.LocalNeighborhoodBoundedness
# Markdown Proof: [[Proof of Local Neighborhood Boundedness]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the ε-δ continuity premise and exhibits the reciprocal function with `f 0 = 0`,
-- which is defined everywhere on `Set.univ` yet unbounded on every neighborhood of `0`.
/--
Demonstrates that removing the ε-δ continuity premise invalidates local neighborhood boundedness:
the function equal to `0` at `0` and `x⁻¹` for `x ≠ 0` is unbounded on every open neighborhood
`(−δ, δ)` of `0` inside `Set.univ`.
-/
lemma local_neighborhood_boundedness_drop_continuity_counterexample :
    let f : ℝ → ℝ := fun x => if x = 0 then 0 else x⁻¹
    (0 : ℝ) ∈ (Set.univ : Set ℝ) ∧
    ¬ (∃ δ > 0, ∃ M > 0, ∀ x ∈ (Set.univ : Set ℝ), |x - 0| < δ → |f x| ≤ M) := by
  intro f
  refine ⟨Set.mem_univ 0, ?_⟩
  rintro ⟨δ, hδ_pos, M, hM_pos, h_bound⟩
  -- Choose a strictly positive point inside `(−δ, δ)` where `x⁻¹ ≥ M + 1`.
  have hM1_pos : 0 < M + 1 := by linarith
  let x : ℝ := min (δ / 2) ((M + 1)⁻¹)
  have hx_pos : 0 < x := lt_min (by linarith) (inv_pos.mpr hM1_pos)
  have hx_ne : x ≠ 0 := ne_of_gt hx_pos
  have hx_lt_δ : |x - 0| < δ := by
    rw [sub_zero, abs_of_pos hx_pos]
    calc
      x ≤ δ / 2 := min_le_left (δ / 2) ((M + 1)⁻¹)
      _ < δ := by linarith
  have hx_le_inv : x ≤ (M + 1)⁻¹ := min_le_right (δ / 2) ((M + 1)⁻¹)
  have h_inv_ge : M + 1 ≤ x⁻¹ := by
    have h_step : ((M + 1)⁻¹)⁻¹ ≤ x⁻¹ := inv_anti₀ hx_pos hx_le_inv
    rwa [inv_inv] at h_step
  have h_fx_eq : f x = x⁻¹ := ite_eq_right hx_ne
  have h_fx_abs : |f x| = x⁻¹ := by
    rw [h_fx_eq, abs_of_pos (inv_pos.mpr hx_pos)]
  have h_le_M : |f x| ≤ M := h_bound x (Set.mem_univ x) hx_lt_δ
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Verifies that `linarith` cannot derive the negation of the theorem's conclusion from its
-- premises.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (ha : a ∈ E)
    (h_cont : ∀ ε > 0, ∃ δ > 0, ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) : True := by
  have _ := (E, f, a)
  have _ := ha
  have _ := h_cont
  fail_if_success
    (have _ : ¬ (∃ δ > 0, ∃ M > 0, ∀ x ∈ E, |x - a| < δ → |f x| ≤ M) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.local_neighborhood_boundedness_drop_continuity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_neighborhood_boundedness_drop_continuity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
