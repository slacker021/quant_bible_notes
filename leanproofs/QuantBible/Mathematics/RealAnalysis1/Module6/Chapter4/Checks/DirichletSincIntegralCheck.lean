import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.DirichletSincIntegral

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.DirichletSincIntegral
# Markdown Proof: [[Proof of Conditional Convergence of the Dirichlet Sinc Integral]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Replaces the decaying factor `1/x` with the constant factor `1` on `[1, ∞)`.
-- The primitive of `sin` remains uniformly bounded by `2`, yet the improper integral
-- `∫_0^B sin x dx = 1 - cos B` fails to converge as `B → ∞`.
/--
Demonstrates that removing the decay condition `v(x) → 0` in Dirichlet's test
admits the bounded-primitive pair `u = sin`, `v = 1` for which the improper
integral `∫_0^B sin x dx` diverges.
-/
lemma dirichlet_sinc_sensitivity_counterexample :
    (∀ B : ℝ, |∫ x in (0 : ℝ)..B, Real.sin x| ≤ 2) ∧
    ¬ ∃ I : ℝ, Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, Real.sin x) atTop (𝓝 I) := by
  constructor
  · intro B
    rw [integral_sin, Real.cos_zero]
    have h1 : |1 - Real.cos B| ≤ |1| + |Real.cos B| := abs_sub 1 (Real.cos B)
    have h2 : |Real.cos B| ≤ 1 := Real.abs_cos_le_one B
    norm_num at h1
    linarith
  · rintro ⟨I, hI⟩
    have h_even : Tendsto (fun n : ℕ => (2 * (n : ℝ)) * Real.pi) atTop atTop := by
      refine Tendsto.atTop_mul_const Real.pi_pos ?_
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
    have h_odd : Tendsto (fun n : ℕ => (2 * (n : ℝ) + 1) * Real.pi) atTop atTop := by
      refine Tendsto.atTop_mul_const Real.pi_pos ?_
      exact ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)).atTop_add
        tendsto_const_nhds
    have h0 : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 I) := by
      refine (hI.comp h_even).congr fun n => ?_
      dsimp only [Function.comp_def]
      rw [integral_sin, Real.cos_zero]
      have : Real.cos (2 * (n : ℝ) * Real.pi) = 1 := by
        rw [show 2 * (n : ℝ) * Real.pi = (n : ℝ) * (2 * Real.pi) by ring,
          Real.cos_nat_mul_two_pi]
      linarith
    have h2 : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 I) := by
      refine (hI.comp h_odd).congr fun n => ?_
      dsimp only [Function.comp_def]
      rw [integral_sin, Real.cos_zero]
      have h_eq : (2 * (n : ℝ) + 1) * Real.pi = Real.pi + (n : ℝ) * (2 * Real.pi) := by ring
      rw [h_eq, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
      norm_num
    have hI0 : (0 : ℝ) = I := tendsto_nhds_unique tendsto_const_nhds h0
    have hI2 : (2 : ℝ) = I := tendsto_nhds_unique tendsto_const_nhds h2
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example : True := by
  fail_if_success
    (have _ :
      ¬ ∃ I : ℝ, Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, Real.sinc x) atTop (𝓝 I) := by
        aesop)
  fail_if_success
    (have _ :
      ¬ ∃ I : ℝ, Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, Real.sinc x) atTop (𝓝 I) := by
        linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.dirichlet_sinc_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichlet_sinc_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
