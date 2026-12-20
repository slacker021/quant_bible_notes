import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.HigherOrderCaratheodorySmoothness

/-!
# Audit File for:
#   QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.HigherOrderCaratheodorySmoothness
# Markdown Proof: [[Proof of Higher-Order Smoothness of the Carathéodory Factor]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `C^{n-1}` regularity premise on `φ`: exhibits `f(x) = |x|` on `U = Set.univ` at
-- `x₀ = 0` with `n = 1` and `φ(x) = sgn(x)`, which satisfies the exact factorization yet fails to
-- satisfy `ContDiffOn ℝ 0 φ U` (continuity on `U`).
/--
Demonstrates that removing the `ContDiffOn ℝ (n - 1) φ U` hypothesis admits a concrete
factorization (`f(x) = |x|`, `φ(x) = sgn(x)` on `ℝ` at `x₀ = 0`, `n = 1`) where `φ` is not
even continuous on `U`.
-/
lemma higher_order_caratheodory_smoothness_sensitivity_counterexample :
    ∃ (U : Set ℝ) (f φ : ℝ → ℝ) (x₀ : ℝ) (n : ℕ),
      1 ≤ n ∧
      IsOpen U ∧
      x₀ ∈ U ∧
      (∀ x ∈ U, f x - f x₀ = φ x * (x - x₀)) ∧
      ¬ ContDiffOn ℝ (n - 1 : ℕ) φ U := by
  refine ⟨Set.univ, fun x => |x|, fun x => if 0 ≤ x then 1 else -1, 0, 1, by decide,
    isOpen_univ, Set.mem_univ 0, ?_, ?_⟩
  · intro x _
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · have hlt : x < 0 := lt_of_not_ge hx
      simp [hx, abs_of_neg hlt]
  · intro h_cd
    have h_cont : ContinuousAt (fun x : ℝ => if 0 ≤ x then (1 : ℝ) else -1) 0 :=
      (h_cd.continuousOn.continuousWithinAt (Set.mem_univ 0)).continuousAt
        (isOpen_univ.mem_nhds (Set.mem_univ 0))
    have h_zero : (if (0 : ℝ) ≤ 0 then (1 : ℝ) else -1) = 1 := by simp
    rw [ContinuousAt, h_zero] at h_cont
    have h_open : Set.Ioi (0 : ℝ) ∈ 𝓝 (1 : ℝ) := Ioi_mem_nhds (by norm_num)
    have h_ev := h_cont.eventually h_open
    rw [Metric.eventually_nhds_iff] at h_ev
    obtain ⟨δ, hδ, h_ball⟩ := h_ev
    have h_mem : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by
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
    (U : Set ℝ)
    (f φ : ℝ → ℝ)
    (x₀ : ℝ)
    (n : ℕ)
    (hn : 1 ≤ n)
    (h_open : IsOpen U)
    (h_mem : x₀ ∈ U) : True := by
  have _ := f
  have _ := φ
  have _ := hn
  have _ := And.intro h_open h_mem
  fail_if_success
    (have _ : ¬ (iteratedDeriv n f x₀ = (n : ℝ) * iteratedDeriv (n - 1) φ x₀) := by aesop)
  fail_if_success
    (have _ : ¬ (iteratedDeriv n f x₀ = (n : ℝ) * iteratedDeriv (n - 1) φ x₀) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.higher_order_caratheodory_smoothness_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms higher_order_caratheodory_smoothness_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
