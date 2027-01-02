import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.SublevelLevelCoercive

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.SublevelLevelCoercive
# Markdown Proof: [[Proof of the Sublevel, Level, and Coercive Compactness Properties ...]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the coercivity premise: the constant function f(x) = 0 on `R^1` is continuous,
-- yet its sublevel set `{x | f x ≤ 1}` is all of `R^1`, which is not compact.
/--
Demonstrates that removing the coercivity hypothesis from `coercive_sublevel_isCompact`
admits a continuous function on $\mathbb{R}^1$ whose sublevel set is not compact.
-/
lemma coercive_sublevel_sensitivity_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (c : ℝ),
      Continuous f ∧ ¬ IsCompact {x : EuclideanSpace ℝ (Fin 1) | f x ≤ c} := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ => 0
  refine ⟨f, 1, continuous_const, ?_⟩
  intro hcomp
  have hbdd : Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
    have h_eq : {x : EuclideanSpace ℝ (Fin 1) | f x ≤ 1} = Set.univ := by
      ext x
      simp [f]
    rw [h_eq] at hcomp
    exact hcomp.isBounded
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))).mp hbdd
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => max R 0 + 1)
  have hy_mem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := hR (Set.mem_univ y)
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hy_mem
  have h_pos : 0 ≤ max R 0 + 1 := by linarith [le_max_right R 0]
  have h_val : max R 0 + 1 ≤ R := by
    simpa [y, Real.sqrt_sq_eq_abs, abs_of_nonneg h_pos] using hy_mem
  linarith [le_max_left R 0]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {m : ℕ}
    (f : EuclideanSpace ℝ (Fin m) → ℝ)
    (c : ℝ)
    (hf : Continuous f)
    (hcoerc : ∀ M : ℝ, ∃ r : ℝ, 0 < r ∧
      ∀ x : EuclideanSpace ℝ (Fin m), r < ‖x‖ → M < f x) : True := by
  have _ := f
  have _ := c
  have _ := hf
  have _ := hcoerc
  fail_if_success
    (have _ : ¬ IsCompact {x : EuclideanSpace ℝ (Fin m) | f x ≤ c} := by aesop)
  fail_if_success
    (have _ : ¬ IsCompact {x : EuclideanSpace ℝ (Fin m) | f x ≤ c} := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks.coercive_sublevel_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coercive_sublevel_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
