import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.FermatsInteriorExtremumLemma

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.FermatsInteriorExtremumLemma
# Markdown Proof: [[Proof of Fermat's Interior Extremum Lemma]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the left accumulation-point premise `h_acc_left` (endpoint extremum on `[0, 1]`),
-- using `f(x) = x` at `x₀ = 0`, where `f` is a local minimum on `[0, 1]` and differentiable,
-- yet `derivWithin f (Set.Icc 0 1) 0 = 1 ≠ 0`.
/--
Demonstrates that removing the left accumulation-point premise admits the
endpoint minimum `x₀ = 0` of `f(x) = x` on `Set.Icc 0 1`, where
`derivWithin f (Set.Icc 0 1) 0 = 1 ≠ 0`.
-/
lemma fermats_interior_extremum_lemma_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 (E ∩ Set.Ioi x₀)) ∧
      (IsLocalMaxOn f E x₀ ∨ IsLocalMinOn f E x₀) ∧
      DifferentiableWithinAt ℝ f E x₀ ∧
      derivWithin f E x₀ ≠ 0 := by
  let E : Set ℝ := Set.Icc (0 : ℝ) 1
  let f : ℝ → ℝ := fun x => x
  refine ⟨E, f, 0, ⟨le_refl 0, by norm_num⟩, ?_, Or.inr ?_, ?_, ?_⟩
  · rw [accPt_iff_frequently, frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let t := min (ε / 2) 1
    have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
    have ht_le_one : t ≤ 1 := min_le_right _ _
    have ht_lt_eps : t < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    refine ⟨t, hball ?_, ne_of_gt ht_pos, ⟨le_of_lt ht_pos, ht_le_one⟩, ht_pos⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact ht_lt_eps
  · exact eventually_nhdsWithin_of_forall fun x hx => hx.1
  · exact differentiableWithinAt_id
  · have h_uniq : UniqueDiffWithinAt ℝ E 0 :=
      uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 ⟨le_refl 0, by norm_num⟩
    have h_deriv : derivWithin f E 0 = 1 :=
      (hasDerivWithinAt_id (0 : ℝ) E).derivWithin h_uniq
    rw [h_deriv]
    norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc_left : AccPt x₀ (𝓟 (E ∩ Set.Iio x₀)))
    (h_acc_right : AccPt x₀ (𝓟 (E ∩ Set.Ioi x₀)))
    (h_ext : IsLocalMaxOn f E x₀ ∨ IsLocalMinOn f E x₀)
    (hf : DifferentiableWithinAt ℝ f E x₀) : True := by
  have _ : x₀ ∈ E ∧ AccPt x₀ (𝓟 (E ∩ Set.Iio x₀)) ∧ AccPt x₀ (𝓟 (E ∩ Set.Ioi x₀)) ∧
      (IsLocalMaxOn f E x₀ ∨ IsLocalMinOn f E x₀) ∧ DifferentiableWithinAt ℝ f E x₀ :=
    ⟨h_mem, h_acc_left, h_acc_right, h_ext, hf⟩
  fail_if_success (have _ : derivWithin f E x₀ ≠ 0 := by aesop)
  fail_if_success (have _ : derivWithin f E x₀ ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.fermats_interior_extremum_lemma_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fermats_interior_extremum_lemma_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
