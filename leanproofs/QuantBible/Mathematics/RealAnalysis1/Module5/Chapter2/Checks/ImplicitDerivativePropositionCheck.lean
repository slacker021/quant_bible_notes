import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.ImplicitDerivativeProposition

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.ImplicitDerivativeProposition
# Markdown Proof: [[Proof of The Implicit Derivative Proposition]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nonvanishing derivative premise `hx'_ne : x' ≠ 0` and exhibits `x t = t ^ 3`,
-- `y t = t` on `U = Set.univ` at `t₀ = 0`: `x` is continuous, strictly increasing, and
-- differentiable at `0` with `x' = 0`, yet no local inverse `t` can be differentiable at `0`.
/--
Demonstrates that removing `x' ≠ 0` admits concrete functions `x t = t ^ 3` and `y t = t`
on `Set.univ` at `t₀ = 0` for which no inverse `t` is differentiable at `x 0 = 0`.
-/
lemma implicit_derivative_proposition_sensitivity_counterexample :
    ∃ (U : Set ℝ) (x y : ℝ → ℝ) (t₀ x' y' : ℝ),
      IsOpen U ∧
      t₀ ∈ U ∧
      ContinuousOn x U ∧
      (StrictMonoOn x U ∨ StrictAntiOn x U) ∧
      HasDerivAt x x' t₀ ∧
      HasDerivAt y y' t₀ ∧
      ¬ ∃ t : ℝ → ℝ,
          t (x t₀) = t₀ ∧
          (∀ u ∈ U, t (x u) = u) ∧
          (∀ v ∈ x '' U, x (t v) = v) ∧
          ContinuousOn t (x '' U) ∧
          HasDerivAt t x'⁻¹ (x t₀) ∧
          HasDerivAt (y ∘ t) (y' / x') (x t₀) := by
  refine ⟨Set.univ, fun t => t ^ 3, fun t => t, 0, 0, 1,
    isOpen_univ, Set.mem_univ 0, (continuous_pow 3).continuousOn, Or.inl ?_, ?_,
    hasDerivAt_id 0, ?_⟩
  · intro a _ b _ hab
    exact (by decide : Odd 3).strictMono_pow hab
  · simpa using hasDerivAt_pow 3 (0 : ℝ)
  · rintro ⟨t, _, h_left, _, _, ht_deriv, _⟩
    have h_comp : HasDerivAt (fun u : ℝ => t (u ^ 3)) (0⁻¹ * 0) 0 := by
      have hx0 : HasDerivAt (fun u : ℝ => u ^ 3) 0 0 := by simpa using hasDerivAt_pow 3 (0 : ℝ)
      exact ht_deriv.comp 0 hx0
    have h_id : (fun u : ℝ => t (u ^ 3)) = id := by
      ext u
      exact h_left u (Set.mem_univ u)
    rw [h_id] at h_comp
    have h_eq : (1 : ℝ) = 0⁻¹ * 0 := (hasDerivAt_id 0).unique h_comp
    norm_num at h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (U : Set ℝ)
    (x y : ℝ → ℝ)
    (t₀ x' y' : ℝ)
    (hU_open : IsOpen U)
    (ht₀ : t₀ ∈ U)
    (hx_cont : ContinuousOn x U)
    (hx_mono : StrictMonoOn x U ∨ StrictAntiOn x U)
    (hx_deriv : HasDerivAt x x' t₀)
    (hy_deriv : HasDerivAt y y' t₀)
    (hx'_ne : x' ≠ 0) : True := by
  have _ : IsOpen U ∧ t₀ ∈ U ∧ ContinuousOn x U ∧ (StrictMonoOn x U ∨ StrictAntiOn x U) ∧
      HasDerivAt x x' t₀ ∧ HasDerivAt y y' t₀ ∧ x' ≠ 0 :=
    ⟨hU_open, ht₀, hx_cont, hx_mono, hx_deriv, hy_deriv, hx'_ne⟩
  fail_if_success
    (have _ : ¬ ∃ t : ℝ → ℝ, HasDerivAt (y ∘ t) (y' / x') (x t₀) := by aesop)
  fail_if_success
    (have _ : ¬ ∃ t : ℝ → ℝ, HasDerivAt (y ∘ t) (y' / x') (x t₀) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.implicit_derivative_proposition_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms implicit_derivative_proposition_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
