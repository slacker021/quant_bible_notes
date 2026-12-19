-- Audit file imports
import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ModulusOfContinuityProperties

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.ModulusOfContinuityProperties
# Markdown Proof: [[Proof of Fundamental Properties of the Modulus of Continuity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

open QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `OrdConnected` (interval) premise from `modulusOfContinuity_subadd` and exhibits
-- the disconnected two-point set `I = {0, 2}` with `f = id` and `δ₁ = δ₂ = 1`, where
-- `ω_f(2) = 2` while `ω_f(1) + ω_f(1) = 0 + 0 = 0`.
/--
Demonstrates that removing the `Set.OrdConnected` premise from `modulusOfContinuity_subadd`
permits a concrete non-empty disconnected subset `I = {0, 2}` where subadditivity fails.
-/
lemma modulusOfContinuity_subadd_sensitivity_counterexample :
    ∃ (I : Set ℝ) (f : ℝ → ℝ) (δ₁ δ₂ : ℝ),
      I.Nonempty ∧
      0 < δ₁ ∧
      0 < δ₂ ∧
      ¬ I.OrdConnected ∧
      ¬ (modulusOfContinuity I f (δ₁ + δ₂) ≤
          modulusOfContinuity I f δ₁ + modulusOfContinuity I f δ₂) := by
  let I : Set ℝ := {0, 2}
  refine ⟨I, id, 1, 1, ⟨0, by simp [I]⟩, by norm_num, by norm_num, ?_, ?_⟩
  · intro h_ord
    have h1 : (1 : ℝ) ∈ I :=
      h_ord.out (x := 0) (y := 2) (by simp [I]) (by simp [I]) ⟨by norm_num, by norm_num⟩
    simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    norm_num at h1
  · have h_unit : modulusOfContinuity I id 1 = 0 := by
      unfold modulusOfContinuity
      apply le_antisymm
      · apply sSup_le
        rintro r ⟨x₁, hx₁, x₂, hx₂, hdist, rfl⟩
        simp only [I, Set.mem_insert_iff, Set.mem_singleton_iff] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl
        · simp
        · norm_num at hdist
        · norm_num at hdist
        · simp
      · exact zero_le
    have h_two : ENNReal.ofReal 2 ≤ modulusOfContinuity I id (1 + 1) := by
      unfold modulusOfContinuity
      have h_mem : ENNReal.ofReal 2 ∈
          {r | ∃ x₁ ∈ I, ∃ x₂ ∈ I, |x₁ - x₂| ≤ 1 + 1 ∧ r = ENNReal.ofReal |id x₁ - id x₂|} := by
        refine ⟨0, by simp [I], 2, by simp [I], by norm_num, ?_⟩
        norm_num
      exact le_sSup h_mem
    intro hle
    rw [h_unit, add_zero] at hle
    have h_zero : ENNReal.ofReal 2 ≤ 0 := le_trans h_two hle
    have h_pos : (0 : ENNReal) < ENNReal.ofReal 2 := ENNReal.ofReal_pos.mpr (by norm_num)
    exact not_lt_of_ge h_zero h_pos

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (I : Set ℝ)
    (f : ℝ → ℝ)
    (δ₁ δ₂ : ℝ)
    (h_ne : I.Nonempty)
    (h_ord : I.OrdConnected)
    (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) : True := by
  have _ : ℝ → ℝ := f
  have _ : I.Nonempty ∧ I.OrdConnected ∧ 0 < δ₁ ∧ 0 < δ₂ := ⟨h_ne, h_ord, hδ₁, hδ₂⟩
  fail_if_success
    (have _ : ¬ (modulusOfContinuity I f (δ₁ + δ₂) ≤
        modulusOfContinuity I f δ₁ + modulusOfContinuity I f δ₂) := by aesop)
  fail_if_success
    (have _ : ¬ (modulusOfContinuity I f (δ₁ + δ₂) ≤
        modulusOfContinuity I f δ₁ + modulusOfContinuity I f δ₂) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.modulusOfContinuity_subadd_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms modulusOfContinuity_subadd_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
