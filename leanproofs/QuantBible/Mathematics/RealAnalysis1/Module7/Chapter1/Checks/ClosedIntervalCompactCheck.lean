import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.ClosedIntervalCompact

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.ClosedIntervalCompact
# Markdown Proof: [[Proof of the Compactness of a Closed m-Dimensional Interval]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the upper-bound condition `x i ≤ b i` and exhibits the closed half-line
-- `[0, ∞)` in `R^1`, which is unbounded and therefore not compact.
/--
Demonstrates that removing the upper bound of a closed interval admits a closed
subset of `ℝ^1` that is not compact.
-/
lemma closed_interval_compact_sensitivity_counterexample :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 1))),
      IsClosed S ∧ ¬ IsCompact S := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x : EuclideanSpace ℝ (Fin 1) | ∀ i : Fin 1, (0 : ℝ) ≤ x i}
  have h_closed : IsClosed S := by
    have h_eq : S = ⋂ i : Fin 1, {x : EuclideanSpace ℝ (Fin 1) | (0 : ℝ) ≤ x i} := by
      ext x
      simp [S]
    rw [h_eq]
    refine isClosed_iInter fun i => ?_
    exact isClosed_le continuous_const ((EuclideanSpace.proj i).continuous)
  have h_not_compact : ¬ IsCompact S := by
    intro h_comp
    have h_bdd : Bornology.IsBounded S := h_comp.isBounded
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp h_bdd
    let r : ℝ := max C 0 + 1
    have h_pos : 0 < r := by linarith [le_max_right C 0]
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => r)
    let y : EuclideanSpace ℝ (Fin 1) := 0
    have hx : x ∈ S := fun _ => le_of_lt h_pos
    have hy : y ∈ S := fun _ => by simp [y]
    have h_le : dist x y ≤ C := hC hx hy
    have h_dist : dist x y = r := by
      calc
        dist x y = ‖x‖ := by simp [y]
        _ = √(∑ i : Fin 1, ‖x i‖ ^ 2) := EuclideanSpace.norm_eq x
        _ = √(r ^ 2) := by simp [x, abs_of_pos h_pos]
        _ = r := Real.sqrt_sq (le_of_lt h_pos)
    linarith [le_max_left C 0]
  exact ⟨S, h_closed, h_not_compact⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {m : ℕ}
    (a b : Fin m → ℝ)
    (h_le : ∀ i : Fin m, a i ≤ b i) : True := by
  have _ := a
  have _ := b
  have _ := h_le
  fail_if_success
    (have _ : ¬ IsCompact {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i ≤ x i ∧ x i ≤ b i} := by
      aesop)
  fail_if_success
    (have _ : ¬ IsCompact {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, a i ≤ x i ∧ x i ≤ b i} := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks.closed_interval_compact_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closed_interval_compact_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks
