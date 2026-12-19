import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.VacuousContinuityIsolatedPoints
import Aesop

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.VacuousContinuityIsolatedPoints
# Markdown Proof: [[Proof of the Vacuous Continuity at Isolated Domain Points]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the isolation hypothesis (`h_isolated`) and exhibits a concrete function on `ℝ`
-- that is discontinuous at `a = 0`.
/--
Demonstrates that removing the isolation premise admits a concrete function on `E = Set.univ`
for which `0 ∈ E` holds, the isolation premise fails, and metric continuity at `0` fails.
-/
lemma vacuous_continuity_at_isolated_point_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      a ∈ E ∧
      ¬ (∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ E, |x - a| < δ₀ → x = a) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) := by
  classical
  refine ⟨Set.univ, fun x => if x = 0 then 0 else 1, 0, Set.mem_univ 0, ?_, ?_⟩
  · -- Show `0` is not an isolated point of `Set.univ`.
    rintro ⟨δ₀, h_δ₀_pos, h_unique⟩
    have h_half_pos : 0 < δ₀ / 2 := by linarith
    have h_dist : |δ₀ / 2 - 0| < δ₀ := by
      rw [sub_zero, abs_of_pos h_half_pos]
      linarith
    have h_eq : δ₀ / 2 = 0 := h_unique (δ₀ / 2) (Set.mem_univ _) h_dist
    linarith
  · -- Show the step function is not continuous at `0` for `ε = 1 / 2`.
    intro h_cont
    obtain ⟨δ, h_δ_pos, h_bound⟩ := h_cont (1 / 2) (by norm_num)
    have h_half_pos : 0 < δ / 2 := by linarith
    have h_half_ne : δ / 2 ≠ 0 := ne_of_gt h_half_pos
    have h_dist : |δ / 2 - 0| < δ := by
      rw [sub_zero, abs_of_pos h_half_pos]
      linarith
    have h_lt : |(if δ / 2 = 0 then (0 : ℝ) else 1) - (if (0 : ℝ) = 0 then 0 else 1)| < 1 / 2 :=
      h_bound (δ / 2) (Set.mem_univ _) h_dist
    simp [h_half_ne] at h_lt
    norm_num at h_lt

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (h_mem : a ∈ E)
    (h_isolated : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ x ∈ E, |x - a| < δ₀ → x = a) : True := by
  have _ := (E, f, a)
  have _ := h_mem
  have _ := h_isolated
  fail_if_success
    (have _ : ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, |x - a| < δ → |f x - f a| < ε) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.vacuous_continuity_at_isolated_point_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vacuous_continuity_at_isolated_point_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
