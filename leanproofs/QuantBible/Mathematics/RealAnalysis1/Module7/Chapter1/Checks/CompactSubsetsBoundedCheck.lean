import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.CompactSubsetsBounded

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.CompactSubsetsBounded
# Markdown Proof: [[Proof of the Boundedness of Compact Subsets of R^m]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the compactness premise and exhibits the full space `Set.univ` in `R^1`,
-- which is non-compact and fails to be bounded.
/--
Demonstrates that removing the compactness hypothesis admits a subset of
$\mathbb{R}^1$ that is not bounded.
-/
lemma compact_subsets_bounded_sensitivity_counterexample :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))),
      ¬ IsCompact K ∧ ¬ Bornology.IsBounded K := by
  have h_not_bdd : ¬ Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro h_bdd
    obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp h_bdd
    let r : ℝ := max C 0 + 1
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => r)
    let y : EuclideanSpace ℝ (Fin 1) := 0
    have h_le : dist x y ≤ C := hC (Set.mem_univ x) (Set.mem_univ y)
    have h_pos : 0 < r := by linarith [le_max_right C 0]
    have h_dist : dist x y = r := by
      calc
        dist x y = ‖x‖ := by simp [y]
        _ = √(∑ i : Fin 1, ‖x i‖ ^ 2) := EuclideanSpace.norm_eq x
        _ = √(r ^ 2) := by simp [x, abs_of_pos h_pos]
        _ = r := Real.sqrt_sq (le_of_lt h_pos)
    linarith [le_max_left C 0]
  refine ⟨Set.univ, ?_, h_not_bdd⟩
  intro h_comp
  exact h_not_bdd (compact_subsets_bounded Set.univ h_comp)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (h_compact : IsCompact K) : True := by
  have _ := K
  have _ := h_compact
  fail_if_success
    (have _ : ¬ Bornology.IsBounded K := by aesop)
  fail_if_success
    (have _ : ¬ Bornology.IsBounded K := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks.compact_subsets_bounded_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compact_subsets_bounded_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks
