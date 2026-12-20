import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.UniquenessOfDifferential

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.UniquenessOfDifferential
# Markdown Proof: [[Proof of the Uniqueness of the Differential and Derivative]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the accumulation-point premise `h_acc` (taking the isolated singleton E = {0})
-- and exhibits two distinct continuous linear functionals satisfying all remaining premises.
/--
Demonstrates that removing the accumulation-point premise `h_acc` allows an isolated
domain `E = {0}` on which `f` is differentiable with two distinct linear functionals
`L₁ = 0` and `L₂ = ContinuousLinearMap.id ℝ ℝ`.
-/
lemma uniqueness_of_differential_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (L₁ L₂ : ℝ →L[ℝ] ℝ),
      x₀ ∈ E ∧
      HasFDerivWithinAt f L₁ E x₀ ∧
      HasFDerivWithinAt f L₂ E x₀ ∧
      L₁ ≠ L₂ := by
  refine ⟨{0}, fun _ => 0, 0, 0, ContinuousLinearMap.id ℝ ℝ, Set.mem_singleton 0, ?_, ?_, ?_⟩
  · exact (hasFDerivAt_const (0 : ℝ) (0 : ℝ)).hasFDerivWithinAt
  · rw [hasFDerivWithinAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c _ => ?_
    simp [nhdsWithin_singleton]
  · intro h_eq
    have h_one : (0 : ℝ →L[ℝ] ℝ) 1 = ContinuousLinearMap.id ℝ ℝ 1 :=
      congrArg (fun L => L 1) h_eq
    norm_num at h_one

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (L₁ L₂ : ℝ →L[ℝ] ℝ)
    (h₁ : HasFDerivWithinAt f L₁ E x₀)
    (h₂ : HasFDerivWithinAt f L₂ E x₀) : True := by
  -- Reference hypotheses to satisfy `linter.unusedVariables` during smoke testing.
  have _ : x₀ ∈ E ∧ AccPt x₀ (𝓟 E) ∧ HasFDerivWithinAt f L₁ E x₀ ∧
    HasFDerivWithinAt f L₂ E x₀ := ⟨h_mem, h_acc, h₁, h₂⟩
  fail_if_success
    (have _ : L₁ ≠ L₂ := by aesop)
  fail_if_success
    (have _ : L₁ ≠ L₂ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.uniqueness_of_differential_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_differential_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks
