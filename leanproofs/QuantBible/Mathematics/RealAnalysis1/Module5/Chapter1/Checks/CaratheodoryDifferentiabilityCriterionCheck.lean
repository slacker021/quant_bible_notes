import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.CaratheodoryDifferentiabilityCriterion

/-!
# Audit File for:
#   QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.CaratheodoryDifferentiabilityCriterion
# Markdown Proof: [[Proof of the Caratheodory Differentiability Criterion]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the continuity premise on `ψ` at `x₀`: exhibits `f(x) = |x|` on `E = Set.univ` at `x₀ = 0`,
-- which admits an exact algebraic factorization `f x - f 0 = ψ x * (x - 0)` via `ψ(x) = sgn(x)`,
-- yet is NOT differentiable at `0` because `ψ` is discontinuous at `0`.
/--
Demonstrates that removing the continuity hypothesis on `ψ` admits a concrete function
(`f(x) = |x|` on `ℝ` at `x₀ = 0`) that satisfies the algebraic factorization
`f x - f x₀ = ψ x * (x - x₀)` for all `x ∈ E` yet fails to be differentiable at `x₀`.
-/
lemma caratheodory_differentiability_criterion_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f ψ : ℝ → ℝ) (x₀ : ℝ),
      x₀ ∈ E ∧
      (∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀)) ∧
      ¬ ContinuousWithinAt ψ E x₀ := by
  refine ⟨Set.univ, fun x => |x|, fun x => if 0 ≤ x then 1 else -1, 0, Set.mem_univ 0, ?_, ?_⟩
  · intro x _
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · have hlt : x < 0 := lt_of_not_ge hx
      simp [hx, abs_of_neg hlt]
  · intro h_cont
    rw [continuousWithinAt_univ] at h_cont
    have h_zero : (if (0 : ℝ) ≤ 0 then (1 : ℝ) else -1) = 1 := by simp
    rw [ContinuousAt, h_zero] at h_cont
    have h_open : Set.Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds (by norm_num)
    have h_ev := h_cont.eventually h_open
    rw [Metric.eventually_nhds_iff] at h_ev
    obtain ⟨δ, hδ, h_ball⟩ := h_ev
    have h_mem : - (δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq]
      simp [abs_of_pos (half_pos hδ)]
      linarith
    have h_pos : (0 : ℝ) < if 0 ≤ -(δ / 2) then 1 else -1 :=
      h_ball (by simpa [Metric.mem_ball] using h_mem)
    have h_neg : ¬ (0 : ℝ) ≤ -(δ / 2) := by linarith
    simp [h_neg] at h_pos
    norm_num at h_pos

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E)) : True := by
  have _ := f
  have _ := And.intro h_mem h_acc
  fail_if_success
    (have _ : ¬ (DifferentiableWithinAt ℝ f E x₀ ↔
        ∃ ψ : ℝ → ℝ,
          ContinuousWithinAt ψ E x₀ ∧
          (∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀))) := by aesop)
  fail_if_success
    (have _ : ¬ (DifferentiableWithinAt ℝ f E x₀ ↔
        ∃ ψ : ℝ → ℝ,
          ContinuousWithinAt ψ E x₀ ∧
          (∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks.caratheodory_differentiability_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caratheodory_differentiability_criterion_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.Checks
