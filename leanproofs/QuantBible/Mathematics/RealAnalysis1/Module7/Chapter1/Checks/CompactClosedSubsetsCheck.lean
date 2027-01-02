import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.CompactClosedSubsets

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.CompactClosedSubsets
# Markdown Proof: [[Proof of the Closedness of Compact Sets and Compactness of Closed Subsets]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke tests.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks

private lemma open_unit_ball_not_closed :
    ¬ IsClosed (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  intro h_closed
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have hp_norm : ‖p‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [p]
  have hp_not_mem : p ∉ Metric.ball x₀ 1 := by
    rw [Metric.mem_ball]
    simp [x₀, hp_norm]
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp h_closed.isOpen_compl p hp_not_mem
  let t : ℝ := max (1 - ε / 2) 0
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => t)
  have ht_nonneg : 0 ≤ t := le_max_right _ _
  have ht_lt_one : t < 1 := max_lt (by linarith) (by norm_num)
  have hy_in_B : y ∈ Metric.ball x₀ 1 := by
    rw [Metric.mem_ball]
    have h_dist : dist y x₀ = t := by
      calc
        dist y x₀ = ‖y‖ := by simp [x₀]
        _ = √(∑ i : Fin 1, ‖y i‖ ^ 2) := EuclideanSpace.norm_eq y
        _ = √(t ^ 2) := by simp [y, abs_of_nonneg ht_nonneg]
        _ = t := Real.sqrt_sq ht_nonneg
    linarith
  have hy_in_ball : y ∈ Metric.ball p ε := by
    rw [Metric.mem_ball]
    have h_sub_nonneg : 0 ≤ 1 - t := by linarith
    have h_dist : dist y p = 1 - t := by
      calc
        dist y p = ‖y - p‖ := dist_eq_norm y p
        _ = √(∑ i : Fin 1, ‖(y - p) i‖ ^ 2) := EuclideanSpace.norm_eq (y - p)
        _ = √((1 - t) ^ 2) := by
              rw [Fin.sum_univ_one]
              have h_coord : (y - p) 0 = t - 1 := rfl
              rw [h_coord, Real.norm_eq_abs, sq_abs]
              congr 1
              ring
        _ = 1 - t := Real.sqrt_sq h_sub_nonneg
    have h_le : 1 - ε / 2 ≤ t := le_max_left _ _
    linarith
  exact hε_sub hy_in_ball hy_in_B

-- Audit 1: Hypothesis-Sensitivity Counterexample for Proposition 1
-- Drops the compactness premise: the open unit ball B(0; 1) in R^1 is neither compact nor closed.
/--
Demonstrates that removing the compactness hypothesis admits a subset of
$\mathbb{R}^1$ that is not closed.
-/
lemma compact_is_closed_sensitivity_counterexample :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))),
      ¬ IsCompact K ∧ ¬ IsClosed K := by
  let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  have h_not_closed : ¬ IsClosed B := open_unit_ball_not_closed
  exact ⟨B, fun h_comp => h_not_closed (compact_is_closed B h_comp), h_not_closed⟩

-- Audit 2: Hypothesis-Sensitivity Counterexample for Proposition 2
-- Drops the closedness premise: B(0; 1) ⊆ closedBall(0; 1) is not closed and not compact.
/--
Demonstrates that removing the closedness hypothesis on $F \subseteq K$ admits a
non-closed subset of a compact set $K \subseteq \mathbb{R}^1$ that is not compact.
-/
lemma closed_subset_of_compact_sensitivity_counterexample :
    ∃ (K F : Set (EuclideanSpace ℝ (Fin 1))),
      IsCompact K ∧ F ⊆ K ∧ ¬ IsClosed F ∧ ¬ IsCompact F := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let F : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball x₀ 1
  have hF_not_closed : ¬ IsClosed F := open_unit_ball_not_closed
  refine ⟨Metric.closedBall x₀ 1, F, isCompact_closedBall x₀ 1, Metric.ball_subset_closedBall,
    hF_not_closed, fun h_comp => hF_not_closed (compact_is_closed F h_comp)⟩

-- Audit 3: Lightweight Poison-Pill Smoke Tests
example
    {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (h_compact : IsCompact K) : True := by
  have _ := K
  have _ := h_compact
  fail_if_success
    (have _ : ¬ IsClosed K := by aesop)
  fail_if_success
    (have _ : ¬ IsClosed K := by linarith)
  trivial

example
    {m : ℕ}
    (K F : Set (EuclideanSpace ℝ (Fin m)))
    (h_compact : IsCompact K)
    (h_sub : F ⊆ K)
    (h_closed : IsClosed F) : True := by
  have _ := K
  have _ := F
  have _ := h_compact
  have _ := h_sub
  have _ := h_closed
  fail_if_success
    (have _ : ¬ IsCompact F := by aesop)
  fail_if_success
    (have _ : ¬ IsCompact F := by linarith)
  trivial

-- Audit 4: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks.compact_is_closed_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compact_is_closed_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks.closed_subset_of_compact_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closed_subset_of_compact_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks
