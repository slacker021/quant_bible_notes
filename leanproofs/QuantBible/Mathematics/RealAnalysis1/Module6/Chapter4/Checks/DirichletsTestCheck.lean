import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.DirichletsTest

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.DirichletsTest
# Markdown Proof: [[Proof of Dirichlet's Test for Improper Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter MeasureTheory Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the vanishing-at-infinity hypothesis (`Tendsto g atTop (nhds 0)`) and takes
-- `f = 1`, `g = 1`? That violates bounded primitive. Instead take `f = 1`? No,
-- take `f = 0`, `g = 1` still converges. For a true violation of convergence:
-- `f(t) = 1`, `g(t) = (t + 1)⁻¹` drops the bounded primitive hypothesis, and
-- `∫_0^B (t + 1)⁻¹ dt = log (B + 1) → ∞` (does not converge).
/--
Demonstrates that removing the uniform primitive bound hypothesis allows a
concrete model (`f(t) = 1`, `g(t) = (t + 1)⁻¹` on `[0, ∞)`) where `g` is
continuously differentiable, antitone, and vanishes at infinity, yet the
improper integral diverges.
-/
lemma dirichlets_test_sensitivity_counterexample :
    ∃ (f g g' : ℝ → ℝ) (a : ℝ),
      (∀ B, a ≤ B → IntervalIntegrable f volume a B) ∧
      (∀ x, a ≤ x → HasDerivAt g (g' x) x) ∧
      (∀ B, a ≤ B → ContinuousOn g' (Set.Icc a B)) ∧
      (AntitoneOn g (Set.Ici a) ∨ MonotoneOn g (Set.Ici a)) ∧
      Tendsto g atTop (nhds 0) ∧
      ¬ (∃ L : ℝ, Tendsto (fun B => ∫ x in a..B, f x * g x) atTop (nhds L)) := by
  refine ⟨fun _ => 1, fun x => (x + 1)⁻¹, fun x => -((x + 1) ^ 2)⁻¹, 0,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B _
    exact intervalIntegrable_const
  · intro x hx
    have h_ne : x + 1 ≠ 0 := by linarith
    have h_id : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
    convert h_id.inv h_ne using 1
    field_simp [h_ne]
  · intro B _ x hx
    have h_ne : (x + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.1])
    exact (((continuousAt_id.add continuousAt_const).pow 2).inv₀ h_ne).neg.continuousWithinAt
  · left
    intro x hx y hy hxy
    have hx_pos : 0 < x + 1 := by linarith [Set.mem_Ici.mp hx]
    exact inv_anti₀ hx_pos (by linarith)
  · exact tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  · rintro ⟨L, hL⟩
    have h_eq : ∀ B : ℝ, 0 ≤ B → ∫ x in (0 : ℝ)..B, (1 : ℝ) * (x + 1)⁻¹ = Real.log (B + 1) := by
      intro B hB
      have h_ftc :
          ∫ x in (0 : ℝ)..B, (x + 1)⁻¹ = Real.log (B + 1) - Real.log (0 + 1) := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro x hx
          have h_x : 0 ≤ x := (Set.uIcc_of_le hB ▸ hx).1
          have h_pos : x + 1 ≠ 0 := by linarith
          simpa using ((hasDerivAt_id x).add_const 1).log h_pos
        · exact (ContinuousOn.inv₀ (continuousOn_id.add continuousOn_const)
            (fun x hx => by
              change x + 1 ≠ 0
              linarith [hx.1])).intervalIntegrable_of_Icc hB
      simpa using h_ftc
    have h_ev : ∀ᶠ B in atTop, ∫ x in (0 : ℝ)..B, (1 : ℝ) * (x + 1)⁻¹ = Real.log (B + 1) :=
      Filter.eventually_atTop.mpr ⟨0, h_eq⟩
    have h_log_tendsto : Tendsto (fun B : ℝ => Real.log (B + 1)) atTop (nhds L) :=
      hL.congr' h_ev
    have h_log_top : Tendsto (fun B : ℝ => Real.log (B + 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
    exact not_tendsto_nhds_of_tendsto_atTop h_log_top L h_log_tendsto

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f g g' : ℝ → ℝ)
    (a M : ℝ)
    (h_M_pos : 0 < M)
    (h_int : ∀ B, a ≤ B → IntervalIntegrable f volume a B)
    (h_bound : ∀ u, a ≤ u → |∫ t in a..u, f t| ≤ M)
    (h_deriv : ∀ x, a ≤ x → HasDerivAt g (g' x) x)
    (h_cont' : ∀ B, a ≤ B → ContinuousOn g' (Set.Icc a B))
    (h_mono : AntitoneOn g (Set.Ici a) ∨ MonotoneOn g (Set.Ici a))
    (h_lim : Tendsto g atTop (nhds 0)) : True := by
  have _ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨h_M_pos, h_int, h_bound, h_deriv, h_cont', h_mono, h_lim⟩
  fail_if_success
    (have _ : ¬ (∃ L : ℝ, Tendsto (fun B => ∫ x in a..B, f x * g x) atTop (nhds L)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ L : ℝ, Tendsto (fun B => ∫ x in a..B, f x * g x) atTop (nhds L)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.dirichlets_test_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichlets_test_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
