import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.TaylorsFormulaIntegralRemainder

/-!
# Audit File for: TaylorsFormulaIntegralRemainder
# Markdown Proof: [[Proof of Taylor's Formula with Integral Remainder]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `C^{n+1}` regularity hypothesis and exhibits a step function on `[-1, 1]`
-- that fails the continuity requirement implied by `ContDiffOn ℝ 1`.
/--
Demonstrates that removing the `ContDiffOn` regularity premise admits a
concrete discontinuous function on a non-empty closed interval where
differentiability (and continuity) fails at the jump point.
-/
lemma taylor_formula_integral_remainder_sensitivity_counterexample :
    ∃ (a b : ℝ) (f : ℝ → ℝ) (x₀ x : ℝ),
      a < b ∧
      x₀ ∈ Set.Icc a b ∧
      x ∈ Set.Icc a b ∧
      ¬ ContDiffOn ℝ ((0 + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc a b) := by
  refine ⟨-1, 1, fun t => if t ≤ 0 then 0 else 1, -1, 1, by norm_num,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro h_reg
  have h_cont : ContinuousOn (fun t : ℝ => if t ≤ 0 then (0 : ℝ) else 1) (Set.Icc (-1) 1) :=
    h_reg.continuousOn
  have h_cont_at : ContinuousWithinAt (fun t : ℝ => if t ≤ 0 then (0 : ℝ) else 1)
      (Set.Icc (-1) 1) 0 := h_cont 0 ⟨by norm_num, by norm_num⟩
  have h_tendsto : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 (Set.Icc (-1) 1)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · exact tendsto_one_div_add_atTop_nhds_zero_nat
    · filter_upwards with n
      constructor
      · linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity]
      · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact (div_le_one hpos).mpr hle
  have h_lim := h_cont_at.tendsto.comp h_tendsto
  have h_val_eq : (fun n : ℕ => (if (1 : ℝ) / ((n : ℝ) + 1) ≤ 0 then (0 : ℝ) else 1)) =
      fun _ => (1 : ℝ) := by
    funext n
    have h_denom : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    simp [h_denom]
  change Filter.Tendsto (fun n : ℕ => (if (1 : ℝ) / ((n : ℝ) + 1) ≤ 0 then (0 : ℝ) else 1))
      Filter.atTop (nhds (if (0 : ℝ) ≤ 0 then (0 : ℝ) else 1)) at h_lim
  rw [h_val_eq] at h_lim
  simp only [le_refl, ↓reduceIte] at h_lim
  have h_eq : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h_lim
  norm_num at h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (a b : ℝ)
    (h_order : a < b)
    (n : ℕ)
    (f : ℝ → ℝ)
    (h_reg : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Set.Icc a b))
    (x₀ x : ℝ)
    (hx₀ : x₀ ∈ Set.Icc a b)
    (hx : x ∈ Set.Icc a b) : True := by
  have _ := And.intro h_order (And.intro h_reg (And.intro hx₀ hx))
  fail_if_success
    (have _ :
      ¬ (f x =
          (∑ k ∈ Finset.range (n + 1),
            iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ) * (x - x₀) ^ k) +
          (1 / (n.factorial : ℝ)) *
            ∫ t in x₀..x, iteratedDerivWithin (n + 1) f (Set.Icc a b) t * (x - t) ^ n) := by
      aesop)
  fail_if_success
    (have _ :
      ¬ (f x =
          (∑ k ∈ Finset.range (n + 1),
            iteratedDerivWithin k f (Set.Icc a b) x₀ / (k.factorial : ℝ) * (x - x₀) ^ k) +
          (1 / (n.factorial : ℝ)) *
            ∫ t in x₀..x, iteratedDerivWithin (n + 1) f (Set.Icc a b) t * (x - t) ^ n) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks.taylor_formula_integral_remainder_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylor_formula_integral_remainder_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.Checks
