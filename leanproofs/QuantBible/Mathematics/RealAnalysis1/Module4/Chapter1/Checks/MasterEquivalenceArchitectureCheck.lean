import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.MasterEquivalenceArchitecture

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.MasterEquivalenceArchitecture
# Markdown Proof: [[Proof of the Master Equivalence Architecture of Continuity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the domain membership premise `a ∈ E` and exhibits a concrete model
-- where `a` is still an accumulation point of `E`, yet `LocalOscillationZeroAt`
-- holds while `HeineContinuousAt` fails (because `f a` is unconstrained on `E`).
/--
Demonstrates that removing `a ∈ E` breaks the implication `(5) → (3)`: taking
`E = Set.Ioi 0`, `a = 0`, and `f(x) = 0` for `x ≠ 0` with `f(0) = 1` gives an
accumulation point `0` of `E` where the local oscillation on `(−δ, δ) ∩ E` is `0`,
yet the sequence `x n = 1 / (n + 1)` in `E` converges to `0` while `f(x n) = 0`
does not converge to `f(0) = 1`.
-/
lemma oscillation_implies_heine_without_mem_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (a : ℝ),
      a ∉ E ∧
      AccPt a (𝓟 E) ∧
      LocalOscillationZeroAt f E a ∧
      ¬ HeineContinuousAt f E a := by
  let E : Set ℝ := Set.Ioi 0
  let f : ℝ → ℝ := fun x => if x = 0 then 1 else 0
  refine ⟨E, f, 0, ?_, ?_, ?_, ?_⟩
  · simp [E]
  · rw [accPt_iff_frequently_nhdsNE, Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    rcases hU with ⟨r, hr, hr_sub⟩
    refine ⟨r / 2, hr_sub ⟨?_, Set.mem_compl_singleton_iff.mpr (by linarith)⟩,
      show 0 < r / 2 by linarith⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  · intro ε hε
    refine ⟨1, by norm_num, fun δ hδ_pos hδ_lt => ?_⟩
    have _ := hδ_pos
    have _ := hδ_lt
    have h_zero : SetOscillation f (Set.Ioo (0 - δ) (0 + δ) ∩ E) ≤ 0 := by
      apply sSup_le
      rintro _ ⟨x₁, ⟨_, hx₁_pos⟩, x₂, ⟨_, hx₂_pos⟩, rfl⟩
      have hx₁_ne : x₁ ≠ 0 := ne_of_gt hx₁_pos
      have hx₂_ne : x₂ ≠ 0 := ne_of_gt hx₂_pos
      simp [f, hx₁_ne, hx₂_ne]
    exact lt_of_le_of_lt h_zero (ENNReal.ofReal_pos.mpr hε)
  · intro h_heine
    let x : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hx_mem : ∀ n, x n ∈ E := fun n => by
      change 0 < 1 / ((n : ℝ) + 1)
      positivity
    have hx_tend : Tendsto x atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      rcases exists_nat_gt (1 / δ) with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (hx_mem n)]
      have h_N_le_n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1 : 1 / δ < (n : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ (by positivity)]
      have h2 := (div_lt_iff₀ hδ).mp h1
      linarith
    have hfx_tend : Tendsto (fun n => f (x n)) atTop (nhds (f 0)) :=
      h_heine x hx_mem hx_tend
    rw [Metric.tendsto_atTop] at hfx_tend
    rcases hfx_tend (1 / 2) (by norm_num) with ⟨N, hN⟩
    have h_dist := hN N le_rfl
    have hxN_ne : x N ≠ 0 := ne_of_gt (hx_mem N)
    simp [f, hxN_ne, Real.dist_eq] at h_dist
    norm_num at h_dist

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (a : ℝ)
    (ha_mem : a ∈ E)
    (ha_acc : AccPt a (𝓟 E)) : True := by
  have _ := E
  have _ := f
  have _ := a
  have _ := ha_mem
  have _ := ha_acc
  fail_if_success
    (have _ : ¬ (EpsilonDeltaContinuousAt f E a → TopologicalContinuousAt f E a) := by aesop)
  fail_if_success
    (have _ : ¬ (EpsilonDeltaContinuousAt f E a → TopologicalContinuousAt f E a) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks.oscillation_implies_heine_without_mem_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms oscillation_implies_heine_without_mem_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter1.Checks
