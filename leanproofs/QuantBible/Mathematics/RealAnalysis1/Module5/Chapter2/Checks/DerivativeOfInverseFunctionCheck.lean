import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.DerivativeOfInverseFunction
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.DerivativeOfInverseFunction
# Markdown Proof: [[Proof of The Derivative of an Inverse Function]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nonzero-derivative premise `hf'_ne : f' ≠ 0` and exhibits `f x = x ^ 3` and
-- `g y = if 0 ≤ y then y^(1/3) else -((-y)^(1/3))`:
-- OR `f x = x ^ 2`? No, `f x = x ^ 3` works cleanly, or even simpler: `f x = x ^ 3` has `f' 0 = 0`,
-- `f'⁻¹ = 0`, and `g` cannot have derivative `0` at `0` because `(f ∘ g)' = 1 ≠ 0`).
-- Using `f x = x ^ 3` with `g y = if 0 ≤ y then y ^ (1/3 : ℝ) else -((-y) ^ (1/3 : ℝ))`:
-- If `HasDerivAt g 0 0`, then `HasDerivAt (f ∘ g) (0 * 0) 0`, contradicting `HasDerivAt id 1 0`.
/--
Demonstrates that removing the nonzero-derivative premise `f' ≠ 0` admits a concrete
differentiable function `f x = x ^ 3` and its continuous inverse `g` at `y₀ = 0` for which
the inverse function rule conclusion `HasDerivAt g (0 : ℝ)⁻¹ 0` fails.
-/
lemma derivative_of_inverse_function_sensitivity_counterexample :
    ∃ (f g : ℝ → ℝ) (f' y₀ : ℝ),
      ContinuousAt g y₀ ∧
      HasDerivAt f f' (g y₀) ∧
      (∀ᶠ y in nhds y₀, f (g y) = y) ∧
      ¬ HasDerivAt g f'⁻¹ y₀ := by
  let g : ℝ → ℝ := fun y =>
    if 0 ≤ y then y ^ ((1 : ℝ) / 3) else -((-y) ^ ((1 : ℝ) / 3))
  refine ⟨fun x => x ^ 3, g, 0, 0, ?_, ?_, ?_, ?_⟩
  · -- ContinuousAt g 0
    have h_right : ContinuousWithinAt (fun y : ℝ => y ^ ((1 : ℝ) / 3)) (Set.Ici 0) 0 :=
      (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 3) (Or.inr (by norm_num))).continuousWithinAt
    have h_left : ContinuousWithinAt (fun y : ℝ => -((-y) ^ ((1 : ℝ) / 3))) (Set.Iic 0) 0 := by
      have h1 : ContinuousAt (fun y : ℝ => (-y) ^ ((1 : ℝ) / 3)) 0 :=
        (Real.continuousAt_rpow_const (-(0 : ℝ)) ((1 : ℝ) / 3) (Or.inr (by norm_num))).comp
          continuous_neg.continuousAt
      exact h1.neg.continuousWithinAt
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · refine (h_left.congr ?_ ?_).mono Set.Iio_subset_Iic_self
      · intro y hy
        simp only [g]
        split_ifs with h
        · have hy0 : y = 0 := le_antisymm hy h
          subst hy0
          simp
        · rfl
      · simp [g]
    · refine (h_right.congr ?_ ?_).mono Set.Ioi_subset_Ici_self
      · intro y hy
        simp [g, Set.mem_Ici.mp hy]
      · simp [g]
  · -- HasDerivAt (fun x => x ^ 3) 0 (g 0)
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0]
    simpa using (hasDerivAt_pow 3 (0 : ℝ))
  · -- ∀ᶠ y in nhds 0, (g y) ^ 3 = y
    filter_upwards with y
    dsimp [g]
    split_ifs with hy
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
      norm_num
    · have hny : 0 ≤ -y := by linarith
      have : -((-y) ^ ((1 : ℝ) / 3)) ^ 3 = -(-y) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hny]
        norm_num
      linarith
  · -- ¬ HasDerivAt g 0⁻¹ 0
    intro hg_deriv
    have hf_deriv : HasDerivAt (fun x : ℝ => x ^ 3) 0 (g 0) := by
      have hg0 : g 0 = 0 := by simp [g]
      rw [hg0]
      simpa using (hasDerivAt_pow 3 (0 : ℝ))
    have hcomp : HasDerivAt (fun y : ℝ => (g y) ^ 3) (0 * (0 : ℝ)⁻¹) 0 :=
      hf_deriv.comp 0 hg_deriv
    have h_eq : (fun y : ℝ => (g y) ^ 3) = id := by
      funext y
      dsimp [g]
      split_ifs with hy
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
        norm_num
      · have hny : 0 ≤ -y := by linarith
        have : -((-y) ^ ((1 : ℝ) / 3)) ^ 3 = -(-y) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hny]
          norm_num
        linarith
    rw [h_eq, zero_mul] at hcomp
    have h_one_eq_zero : (1 : ℝ) = 0 := (hasDerivAt_id 0).unique hcomp
    norm_num at h_one_eq_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f g : ℝ → ℝ)
    (f' y₀ : ℝ)
    (hg_cont : ContinuousAt g y₀)
    (hf_deriv : HasDerivAt f f' (g y₀))
    (hf'_ne : f' ≠ 0)
    (h_inv : ∀ᶠ y in nhds y₀, f (g y) = y) : True := by
  have _ : ContinuousAt g y₀ ∧ HasDerivAt f f' (g y₀) ∧ f' ≠ 0 ∧ (∀ᶠ y in nhds y₀, f (g y) = y) :=
    ⟨hg_cont, hf_deriv, hf'_ne, h_inv⟩
  fail_if_success
    (have _ : ¬ HasDerivAt g f'⁻¹ y₀ := by aesop)
  fail_if_success
    (have _ : ¬ HasDerivAt g f'⁻¹ y₀ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.derivative_of_inverse_function_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms derivative_of_inverse_function_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
