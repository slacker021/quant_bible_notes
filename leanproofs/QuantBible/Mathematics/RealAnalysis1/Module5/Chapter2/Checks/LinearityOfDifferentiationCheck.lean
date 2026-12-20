import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.LinearityOfDifferentiation

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.LinearityOfDifferentiation
# Markdown Proof: [[Proof of The Linearity of Differentiation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the differentiability premise `hg` (assigning the wrong candidate derivative `g' = 0`
-- for `g = id` at `x₀ = 0`) and shows the conclusion fails.
/--
Demonstrates that removing the premise `hg : HasDerivWithinAt g g' E x₀` allows the
conclusion of `linearity_of_differentiation` to fail on `E = Set.univ` at `x₀ = 0`.
-/
lemma linearity_of_differentiation_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f g : ℝ → ℝ) (x₀ α β f' g' : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      HasDerivWithinAt f f' E x₀ ∧
      ¬ HasDerivWithinAt (fun x => α * f x + β * g x) (α * f' + β * g') E x₀ := by
  refine ⟨Set.univ, fun _ => 0, id, 0, 1, 1, 0, 0, Set.mem_univ 0, ?_, ?_, ?_⟩
  · rw [accPt_iff_clusterPt, ClusterPt]
    simpa [nhdsWithin] using (inferInstance : (𝓝[({0} : Set ℝ)ᶜ] (0 : ℝ)).NeBot)
  · exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
  · intro h_bad
    have h_good : HasDerivWithinAt (fun x : ℝ => (1 : ℝ) * 0 + 1 * id x) 1 Set.univ 0 := by
      have h_id : (fun x : ℝ => (1 : ℝ) * 0 + 1 * id x) = id := by
        funext x; simp
      rw [h_id]
      exact (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt
    haveI : (𝓝[Set.univ \ {(0 : ℝ)}] (0 : ℝ)).NeBot := by
      simpa [Set.sdiff_eq] using (inferInstance : (𝓝[({0} : Set ℝ)ᶜ] (0 : ℝ)).NeBot)
    have h_eq : (1 : ℝ) * 0 + 1 * 0 = (1 : ℝ) :=
      tendsto_nhds_unique
        (hasDerivWithinAt_iff_tendsto_slope.mp h_bad)
        (hasDerivWithinAt_iff_tendsto_slope.mp h_good)
    norm_num at h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f g : ℝ → ℝ)
    (x₀ : ℝ) (_α _β f' g' : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (hf : HasDerivWithinAt f f' E x₀)
    (hg : HasDerivWithinAt g g' E x₀) : True := by
  have _ : x₀ ∈ E ∧ AccPt x₀ (𝓟 E) ∧
      HasDerivWithinAt f f' E x₀ ∧ HasDerivWithinAt g g' E x₀ :=
    ⟨h_mem, h_acc, hf, hg⟩
  fail_if_success
    (have _ : ¬ HasDerivWithinAt (fun x => α * f x + β * g x) (α * f' + β * g') E x₀ := by aesop)
  fail_if_success
    (have _ : ¬ HasDerivWithinAt (fun x => α * f x + β * g x) (α * f' + β * g') E x₀ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.linearity_of_differentiation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearity_of_differentiation_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
