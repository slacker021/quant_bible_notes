import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.RemovableDiscontinuities
import Aesop

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.RemovableDiscontinuities
# Markdown Proof: [[Proof of Removable Discontinuities and Continuous Extensions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the punctured limit hypothesis (`h_limit`) and exhibits a concrete model on `Set.univ`
-- where `0` is an accumulation point, `L ≠ f 0`, `h_limit` fails, and `removableExtension f 0 L`
-- is not continuous at `0`.
/--
Demonstrates that removing the punctured functional limit premise admits a concrete function
on `Set.univ` with an accumulation point at `0` and `L ≠ f 0` for which the modified function
`removableExtension f 0 L` fails to be continuous at `0`.
-/
lemma removable_discontinuity_continuous_extension_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a L : ℝ),
      a ∈ E ∧
      (∀ δ₀ : ℝ, 0 < δ₀ → ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ₀) ∧
      L ≠ f a ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L| < ε) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ E, |x - a| < δ → |removableExtension f a L x - removableExtension f a L a| < ε) := by
  refine ⟨Set.univ, fun _ => 1, 0, 0, Set.mem_univ 0, ?_, by norm_num, ?_, ?_⟩
  · -- Certify that `0` is an accumulation point of `Set.univ`.
    intro δ₀ h_δ₀_pos
    refine ⟨δ₀ / 2, Set.mem_univ _, ?_, ?_⟩
    · rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    · rw [sub_zero, abs_of_pos (by linarith)]
      linarith
  · -- Certify that the punctured limit of the constant function `1` at `0` is not `0`.
    intro h_lim
    obtain ⟨δ, h_δ_pos, h_bound⟩ := h_lim (1 / 2) (by norm_num)
    have h_pos_dist : 0 < |δ / 2 - 0| := by
      rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    have h_lt_dist : |δ / 2 - 0| < δ := by
      rw [sub_zero, abs_of_pos (by linarith)]
      linarith
    have h_lt : |(1 : ℝ) - 0| < 1 / 2 :=
      h_bound (δ / 2) (Set.mem_univ _) h_pos_dist h_lt_dist
    norm_num at h_lt
  · -- Certify that `removableExtension (fun _ => 1) 0 0` is discontinuous at `0`.
    intro h_cont
    obtain ⟨δ, h_δ_pos, h_bound⟩ := h_cont (1 / 2) (by norm_num)
    have h_half_pos : 0 < δ / 2 := by linarith
    have h_half_ne : δ / 2 ≠ 0 := ne_of_gt h_half_pos
    have h_lt_dist : |δ / 2 - 0| < δ := by
      rw [sub_zero, abs_of_pos h_half_pos]
      linarith
    have h_lt : |removableExtension (fun _ => 1) 0 0 (δ / 2) - removableExtension (fun _ => 1) 0 0 0| < 1 / 2 :=
      h_bound (δ / 2) (Set.mem_univ _) h_lt_dist
    rw [removableExtension_ne (fun _ => 1) 0 0 (δ / 2) h_half_ne,
        removableExtension_self (fun _ => 1) 0 0] at h_lt
    norm_num at h_lt

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a L : ℝ)
    (h_mem : a ∈ E)
    (h_accum : ∀ δ₀ : ℝ, 0 < δ₀ → ∃ x ∈ E, 0 < |x - a| ∧ |x - a| < δ₀)
    (h_limit : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ E, 0 < |x - a| → |x - a| < δ → |f x - L| < ε)
    (h_ne : L ≠ f a) : True := by
  have _ := (E, f, a, L)
  have _ := And.intro h_mem (And.intro h_accum (And.intro h_limit h_ne))
  fail_if_success
    (have _ : ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ E, |x - a| < δ →
          |removableExtension f a L x - removableExtension f a L a| < ε) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x ∈ E, |x - a| < δ →
          |removableExtension f a L x - removableExtension f a L a| < ε) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.removable_discontinuity_continuous_extension_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms removable_discontinuity_continuous_extension_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
