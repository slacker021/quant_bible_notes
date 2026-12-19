import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.CantorsUniformContinuity
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.CantorsUniformContinuity
# Markdown Proof: [[Proof of Cantor's Uniform Continuity Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `IsCompact K` premise and exhibits `f(x) = 1 / x` on the non-compact open
-- interval `(0, 1)`, which is continuous on `(0, 1)` yet fails uniform continuity.
/--
Demonstrates that removing compactness of the domain `K` invalidates Cantor's uniform
continuity theorem, witnessed by the reciprocal function `x ↦ 1 / x` on `(0, 1)`.
-/
lemma cantors_uniform_continuity_sensitivity_counterexample :
    ∃ (K : Set ℝ) (f : ℝ → ℝ),
      ContinuousOn f K ∧
      ¬ IsCompact K ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x₁ ∈ K, ∀ x₂ ∈ K, |x₁ - x₂| < δ → |f x₁ - f x₂| < ε) := by
  refine ⟨Set.Ioo (0 : ℝ) 1, fun x => 1 / x, ?_, ?_, ?_⟩
  · -- Verify continuity of `x ↦ 1 / x` on `(0, 1)` with explicit non-zero domain guard.
    refine continuousOn_const.div continuousOn_id ?_
    intro x hx
    exact ne_of_gt hx.1
  · -- Show `(0, 1)` is not compact because it is not closed (`0` is a limit point not in `(0, 1)`).
    intro h_compact
    have h_closed : IsClosed (Set.Ioo (0 : ℝ) 1) := h_compact.isClosed
    have h_zero_mem_closure : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [Metric.mem_closure_iff]
      intro ε hε_pos
      refine ⟨min (ε / 2) (1 / 2), ?_, ?_⟩
      · exact ⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      · rw [Real.dist_eq, zero_sub, abs_neg,
          abs_of_pos (lt_min (by linarith) (by norm_num))]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have h_zero_mem : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := h_closed.closure_subset h_zero_mem_closure
    linarith [h_zero_mem.1]
  · -- Show `x ↦ 1 / x` is not uniformly continuous on `(0, 1)` at tolerance `ε = 1`.
    intro h_uc
    obtain ⟨δ, hδ_pos, h_delta⟩ := h_uc 1 one_pos
    let x₁ : ℝ := min (δ / 2) (1 / 2)
    let x₂ : ℝ := x₁ / 2
    have hx₁_pos : 0 < x₁ := lt_min (by linarith) (by norm_num)
    have hx₁_lt_one : x₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hx₁_le_half : x₁ ≤ 1 / 2 := min_le_right _ _
    have hx₁_le_δ : x₁ ≤ δ / 2 := min_le_left _ _
    have hx₁_mem : x₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₁_pos, hx₁_lt_one⟩
    have hx₂_mem : x₂ ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp [x₂]
      exact ⟨by linarith, by linarith⟩
    have h_x_dist : |x₁ - x₂| < δ := by
      have h_sub : x₁ - x₂ = x₁ / 2 := by dsimp [x₂]; ring
      rw [h_sub, abs_of_pos (by linarith)]
      linarith
    have h_f_lt : |1 / x₁ - 1 / x₂| < 1 := h_delta x₁ hx₁_mem x₂ hx₂_mem h_x_dist
    have hx₁_ne : x₁ ≠ 0 := ne_of_gt hx₁_pos
    have h_f_eq : |1 / x₁ - 1 / x₂| = 1 / x₁ := by
      have h_calc : 1 / x₁ - 1 / x₂ = -(1 / x₁) := by
        dsimp [x₂]
        field_simp [hx₁_ne]
        ring
      rw [h_calc, abs_neg, abs_of_pos (div_pos one_pos hx₁_pos)]
    have h_f_ge : (1 : ℝ) ≤ 1 / x₁ := by
      rw [le_div_iff₀ hx₁_pos]
      linarith
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (K : Set ℝ)
    (f : ℝ → ℝ)
    (h_compact : IsCompact K)
    (h_cont : ContinuousOn f K) : True := by
  have _ : IsCompact K ∧ ContinuousOn f K := ⟨h_compact, h_cont⟩
  fail_if_success
    (have _ :
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x₁ ∈ K, ∀ x₂ ∈ K, |x₁ - x₂| < δ → |f x₁ - f x₂| < ε) := by
      aesop)
  fail_if_success
    (have _ :
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
          ∀ x₁ ∈ K, ∀ x₂ ∈ K, |x₁ - x₂| < δ → |f x₁ - f x₂| < ε) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.cantors_uniform_continuity_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cantors_uniform_continuity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
