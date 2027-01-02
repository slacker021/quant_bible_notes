import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.GlobalCompactContinuity

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.GlobalCompactContinuity
# Markdown Proof: [[Proof of the Global Properties of Continuous Mappings on Compact Sets]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the compactness premise (replacing it with the open unit ball in `R^1`)
-- and exhibits a continuous real-valued function that does not attain its maximum.
/--
Demonstrates that removing the compactness hypothesis from `extreme_value_on_compact`
admits a continuous function on a non-empty bounded subset of $\mathbb{R}^1$ that fails
to attain a global maximum.
-/
lemma extreme_value_sensitivity_counterexample :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1)))
      (f : EuclideanSpace ℝ (Fin 1) → ℝ),
      K.Nonempty ∧ Bornology.IsBounded K ∧ ContinuousOn f K ∧
      ¬ ∃ x_max ∈ K, ∀ x ∈ K, f x ≤ f x_max := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x 0
  have hKne : K.Nonempty := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hKbdd : Bornology.IsBounded K := Metric.isBounded_ball
  have hf : ContinuousOn f K := (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousOn
  refine ⟨K, f, hKne, hKbdd, hf, ?_⟩
  rintro ⟨x_max, hx_mem, hx_max⟩
  have hnorm_lt : ‖x_max‖ < 1 := by
    simpa [K, Metric.mem_ball, dist_zero_right] using hx_mem
  have h_abs_lt_one : |x_max 0| < 1 := by
    rw [EuclideanSpace.norm_eq] at hnorm_lt
    simpa [Real.sqrt_sq_eq_abs] using hnorm_lt
  have hcoord_lt : x_max 0 < 1 := (abs_lt.mp h_abs_lt_one).2
  let t : ℝ := (x_max 0 + 1) / 2
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => t)
  have ht_gt : x_max 0 < t := by dsimp [t]; linarith
  have ht_lt : t < 1 := by dsimp [t]; linarith
  have ht_gt_neg : -1 < t := by
    have h_ge_neg : -1 < x_max 0 := (abs_lt.mp h_abs_lt_one).1
    dsimp [t]; linarith
  have hy_mem : y ∈ K := by
    rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    have h_abs_lt : |t| < 1 := abs_lt.mpr ⟨ht_gt_neg, ht_lt⟩
    simpa [y, Real.sqrt_sq_eq_abs] using h_abs_lt
  have hle : f y ≤ f x_max := hx_max y hy_mem
  have : t ≤ x_max 0 := by simpa [f, y] using hle
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (hKne : K.Nonempty)
    (hK : IsCompact K)
    (hf : ContinuousOn f K) : True := by
  have _ := K
  have _ := f
  have _ := hKne
  have _ := hK
  have _ := hf
  fail_if_success
    (have _ : ¬ ∃ x_max ∈ K, ∀ x ∈ K, f x ≤ f x_max := by aesop)
  fail_if_success
    (have _ : ¬ ∃ x_max ∈ K, ∀ x ∈ K, f x ≤ f x_max := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks.extreme_value_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extreme_value_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
