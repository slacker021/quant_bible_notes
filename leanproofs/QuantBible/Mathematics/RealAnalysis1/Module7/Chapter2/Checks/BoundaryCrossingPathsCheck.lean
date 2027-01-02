import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.BoundaryCrossingPaths

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.BoundaryCrossingPaths
# Markdown Proof: [[Proof of the Boundary-Crossing Theorem for Paths in R^m]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

open Metric Set

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the continuity hypothesis on Γ: take M = B(0; 1) ⊆ ℝ¹ and the step function
-- Γ(t) = 0 for t < 1/2 and Γ(t) = 2 for t ≥ 1/2 on [0, 1].
-- It starts in interior M and ends in interior Mᶜ, yet never intersects frontier M.
/--
Demonstrates that removing the continuity hypothesis on `Γ` allows a path from
`interior M` to `interior Mᶜ` in `ℝ¹` that never crosses `frontier M`.
-/
lemma boundary_crossing_sensitivity_counterexample :
    ∃ (M : Set (EuclideanSpace ℝ (Fin 1)))
      (x₀ x₁ : EuclideanSpace ℝ (Fin 1))
      (Γ : ℝ → EuclideanSpace ℝ (Fin 1)),
      x₀ ∈ interior M ∧ x₁ ∈ interior Mᶜ ∧
      Γ 0 = x₀ ∧ Γ 1 = x₁ ∧ ¬ ContinuousOn Γ (Icc 0 1) ∧
      ∀ t ∈ Icc 0 1, Γ t ∉ frontier M := by
  let M : Set (EuclideanSpace ℝ (Fin 1)) := Metric.ball 0 1
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (2 : ℝ)
  let Γ : ℝ → EuclideanSpace ℝ (Fin 1) := fun t => if t < 1 / 2 then x₀ else x₁
  have hx₀ : x₀ ∈ interior M := by
    rw [Metric.isOpen_ball.interior_eq]
    exact Metric.mem_ball_self one_pos
  have hx₁ : x₁ ∈ interior Mᶜ := by
    have hE_open : IsOpen {x : EuclideanSpace ℝ (Fin 1) | 1 < dist x 0} :=
      isOpen_lt continuous_const (continuous_id.dist continuous_const)
    have hE_sub : {x : EuclideanSpace ℝ (Fin 1) | 1 < dist x 0} ⊆ Mᶜ := by
      intro x hx hxM
      have h1 : dist x 0 < 1 := hxM
      have h2 : 1 < dist x 0 := hx
      linarith
    have hx₁_E : x₁ ∈ {x : EuclideanSpace ℝ (Fin 1) | 1 < dist x 0} := by
      change 1 < dist x₁ 0
      have : dist x₁ 0 = 2 := by
        rw [dist_zero_right, show x₁ = EuclideanSpace.single 0 (2 : ℝ) from rfl, PiLp.norm_single]
        norm_num
      linarith
    exact interior_maximal hE_sub hE_open hx₁_E
  have hΓ0 : Γ 0 = x₀ := by norm_num [Γ]
  have hΓ1 : Γ 1 = x₁ := by norm_num [Γ]
  have hno_cross : ∀ t ∈ Icc 0 1, Γ t ∉ frontier M := by
    intro t _ ht_fr
    by_cases ht : t < 1 / 2
    · have : Γ t = x₀ := if_pos ht
      rw [this] at ht_fr
      exact ht_fr.2 hx₀
    · have : Γ t = x₁ := if_neg ht
      rw [this] at ht_fr
      have hx₁_not_cl : x₁ ∉ closure M := by
        intro hcl
        have h_le : dist x₁ 0 ≤ 1 := Metric.closure_ball_subset_closedBall hcl
        have h_eq : dist x₁ 0 = 2 := by
          rw [dist_zero_right, show x₁ = EuclideanSpace.single 0 (2 : ℝ) from rfl, PiLp.norm_single]
          norm_num
        linarith
      exact hx₁_not_cl ht_fr.1
  have h_not_cont : ¬ ContinuousOn Γ (Icc 0 1) := by
    intro hcont
    obtain ⟨t, ht_Icc, ht_fr⟩ :=
      boundary_crossing_path M x₀ x₁ 0 1 Γ hx₀ hx₁ zero_lt_one hcont hΓ0 hΓ1
    exact hno_cross t ht_Icc ht_fr
  exact ⟨M, x₀, x₁, Γ, hx₀, hx₁, hΓ0, hΓ1, h_not_cont, hno_cross⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {m : ℕ}
    (M : Set (EuclideanSpace ℝ (Fin m)))
    (x₀ x₁ : EuclideanSpace ℝ (Fin m))
    (α β : ℝ)
    (Γ : ℝ → EuclideanSpace ℝ (Fin m))
    (hx₀ : x₀ ∈ interior M)
    (hx₁ : x₁ ∈ interior Mᶜ)
    (hαβ : α < β)
    (hΓ : ContinuousOn Γ (Icc α β))
    (hΓα : Γ α = x₀)
    (hΓβ : Γ β = x₁) : True := by
  have _ := M
  have _ := x₀
  have _ := x₁
  have _ := α
  have _ := β
  have _ := Γ
  have _ := hx₀
  have _ := hx₁
  have _ := hαβ
  have _ := hΓ
  have _ := hΓα
  have _ := hΓβ
  fail_if_success
    (have _ : ∃ t ∈ Icc α β, Γ t ∈ frontier M := by aesop)
  fail_if_success
    (have _ : ∃ t ∈ Icc α β, Γ t ∈ frontier M := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks.boundary_crossing_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundary_crossing_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
