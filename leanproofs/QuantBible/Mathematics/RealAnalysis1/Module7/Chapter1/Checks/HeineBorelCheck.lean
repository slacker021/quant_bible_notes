import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.HeineBorel

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.HeineBorel
# Markdown Proof: [[Proof of the Heine-Borel Characterization of Compactness in R^m]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the closedness premise and exhibits the open unit ball in `R^1`,
-- which is bounded but neither closed nor compact.
/--
Demonstrates that removing the closedness hypothesis admits a bounded subset of
$\mathbb{R}^1$ that is not compact.
-/
lemma heine_borel_sensitivity_counterexample :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))),
      Bornology.IsBounded K ∧ ¬ IsClosed K ∧ ¬ IsCompact K := by
  let K : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1
  have h_bdd : Bornology.IsBounded K := Metric.isBounded_ball
  have h_not_closed : ¬ IsClosed K := by
    intro h_closed
    let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
    have h_p_not_mem : p ∉ K := by
      simp [K, Metric.mem_ball, p, EuclideanSpace.norm_eq]
    have h_mem_closure : p ∈ closure K := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := max 0 (1 - ε / 2)
      let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => t)
      have ht_nonneg : 0 ≤ t := le_max_left 0 (1 - ε / 2)
      have ht_lt_one : t < 1 := max_lt (by norm_num) (by linarith)
      have hq_mem : q ∈ K := by
        rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
        simpa [q, abs_of_nonneg ht_nonneg, Real.sqrt_sq ht_nonneg] using ht_lt_one
      have h_dist : dist p q < ε := by
        rw [dist_eq_norm, EuclideanSpace.norm_eq]
        have h_diff_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr (le_of_lt ht_lt_one)
        have h_diff_lt : 1 - t < ε := by
          have : 1 - ε / 2 ≤ t := le_max_right 0 (1 - ε / 2)
          linarith
        simpa [p, q, abs_of_nonneg h_diff_nonneg, Real.sqrt_sq h_diff_nonneg] using h_diff_lt
      exact ⟨q, hq_mem, h_dist⟩
    rw [h_closed.closure_eq] at h_mem_closure
    exact h_p_not_mem h_mem_closure
  refine ⟨K, h_bdd, h_not_closed, ?_⟩
  intro h_compact
  exact h_not_closed ((heine_borel K).mp h_compact).1

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (h_closed : IsClosed K)
    (h_bdd : Bornology.IsBounded K) : True := by
  have _ := K
  have _ := h_closed
  have _ := h_bdd
  fail_if_success
    (have _ : ¬ IsCompact K := by aesop)
  fail_if_success
    (have _ : ¬ IsCompact K := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks.heine_borel_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heine_borel_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks
