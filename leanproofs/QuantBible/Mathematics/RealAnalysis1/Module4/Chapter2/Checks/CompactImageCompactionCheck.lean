import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.CompactImageCompaction
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Aesop

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.CompactImageCompaction
# Markdown Proof: [[Proof of Compact Image Compaction]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `IsCompact K` premise and exhibits `f = id` on `K = Set.Ioo (0 : ℝ) 1`,
-- which is continuous on `K` yet whose image `id '' (0, 1) = (0, 1)` is not compact.
/--
Demonstrates that removing compactness from `compact_image_compaction` invalidates the conclusion:
the identity function `id` is continuous on the non-compact open interval `(0, 1)`, yet its image
`id '' (0, 1)` is not compact.
-/
lemma compact_image_compaction_sensitivity_counterexample :
    ∃ (K : Set ℝ) (f : ℝ → ℝ),
      ContinuousOn f K ∧
      ¬ IsCompact K ∧
      ¬ IsCompact (f '' K) := by
  have h_cont : ContinuousOn (id : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) := continuousOn_id
  have h_not_compact : ¬ IsCompact (Set.Ioo (0 : ℝ) 1) := by
    intro h_compact
    have h_closed : IsClosed (Set.Ioo (0 : ℝ) 1) := h_compact.isClosed
    have h_mem : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 2) ∈ Set.Ioo (0 : ℝ) 1 := by
      intro n
      have h_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h_gt_one : (1 : ℝ) < (n : ℝ) + 2 := by
        have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact ⟨by positivity, by rwa [div_lt_one h_pos]⟩
    have h_tendsto : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have h_shift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
        tendsto_add_atTop_nat 1
      have h_base : Tendsto (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp h_shift
      refine h_base.congr fun n => ?_
      push_cast
      ring
    have h_zero_mem : (0 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 :=
      h_closed.mem_of_tendsto h_tendsto (Eventually.of_forall h_mem)
    exact lt_irrefl 0 h_zero_mem.1
  have h_img_not_compact : ¬ IsCompact ((id : ℝ → ℝ) '' Set.Ioo (0 : ℝ) 1) := by
    simp [h_not_compact]
  exact ⟨Set.Ioo (0 : ℝ) 1, id, h_cont, h_not_compact, h_img_not_compact⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (K : Set ℝ)
    (f : ℝ → ℝ)
    (h_compact : IsCompact K)
    (h_cont : ContinuousOn f K) : True := by
  have _ : IsCompact K ∧ ContinuousOn f K := ⟨h_compact, h_cont⟩
  fail_if_success (have _ : ¬ IsCompact (f '' K) := by aesop)
  fail_if_success (have _ : ¬ IsCompact (f '' K) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.compact_image_compaction_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compact_image_compaction_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
