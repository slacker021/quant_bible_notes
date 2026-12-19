import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.ClosedPreimageDuality
import Mathlib.Tactic.Linarith
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.ClosedPreimageDuality
# Markdown Proof: [[Proof of the Closed Preimage Duality]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `IsClosed F` premise and exhibits a continuous function on `ℝ` with a non-closed
-- target set `F = Set.Ioo (0 : ℝ) 1` whose preimage cannot be written as `K ∩ E` for any closed set `K`.
/--
Demonstrates that removing the closedness assumption on the codomain set `F` invalidates
the closed-preimage conclusion even for the continuous identity function on `ℝ`.
-/
lemma closed_preimage_duality_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (F : Set ℝ),
      (∀ a ∈ E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ∧
      ¬ IsClosed F ∧
      ¬ (∃ K : Set ℝ, IsClosed K ∧ E ∩ f ⁻¹' F = K ∩ E) := by
  have h_not_closed : ¬ IsClosed (Set.Ioo (0 : ℝ) 1) := by
    intro h_closed
    have h_open_compl : IsOpen (Set.Ioo (0 : ℝ) 1)ᶜ := h_closed.isOpen_compl
    have h0_mem : (0 : ℝ) ∈ (Set.Ioo (0 : ℝ) 1)ᶜ := by
      simp [Set.mem_Ioo]
    obtain ⟨δ, hδ_pos, h_sub⟩ := Metric.isOpen_iff.mp h_open_compl 0 h0_mem
    let y : ℝ := min (δ / 2) (1 / 2)
    have hy_pos : 0 < y := lt_min (by linarith) (by linarith)
    have hy_lt_one : y < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hy_lt_delta : y < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hy_ball : y ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos]
      exact hy_lt_delta
    have hy_not_mem : y ∈ (Set.Ioo (0 : ℝ) 1)ᶜ := h_sub hy_ball
    exact hy_not_mem ⟨hy_pos, hy_lt_one⟩
  refine ⟨Set.univ, id, Set.Ioo (0 : ℝ) 1, ?_, h_not_closed, ?_⟩
  · intro a _ ε hε_pos
    exact ⟨ε, hε_pos, fun _ _ h_dist => h_dist⟩
  · rintro ⟨K, hK_closed, h_eq⟩
    have h_K_eq : K = Set.Ioo (0 : ℝ) 1 := by
      ext x
      have hx := Set.ext_iff.mp h_eq x
      simpa using hx.symm
    rw [h_K_eq] at hK_closed
    exact h_not_closed hK_closed

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example (E : Set ℝ) (f : ℝ → ℝ) : True := by
  have _ := (E, f)
  fail_if_success
    (have _ :
      ¬ ((∀ a ∈ E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
          (∀ F : Set ℝ, IsClosed F → ∃ K : Set ℝ, IsClosed K ∧ E ∩ f ⁻¹' F = K ∩ E)) := by
      aesop)
  fail_if_success
    (have _ :
      ¬ ((∀ a ∈ E, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
            ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) ↔
          (∀ F : Set ℝ, IsClosed F → ∃ K : Set ℝ, IsClosed K ∧ E ∩ f ⁻¹' F = K ∩ E)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.closed_preimage_duality_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closed_preimage_duality_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
