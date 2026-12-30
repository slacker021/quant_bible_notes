import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperLinearity

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.ImproperLinearity
# Markdown Proof: [[Proof of Vector Space Linearity of Improper Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks

open Filter MeasureTheory Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the convergence premise `hf_lim` for `f(x) = 1` on `[0, ∞)` while keeping `g = 0`
-- convergent and both functions interval-integrable on every `[0, B]`. The integral of
-- `1 * f + 0 * g` diverges to `+∞` and therefore fails to converge to any finite `I_f`.
/--
Demonstrates that removing the convergence premise `hf_lim` admits a concrete model
(`f = 1`, `g = 0`, `a = 0`, `α = 1`, `β = 0`) that is interval-integrable on every compact
subinterval `[0, B]` yet whose improper integral fails to converge to `0`.
-/
lemma improper_integral_linearity_sensitivity_counterexample :
    ∃ (f g : ℝ → ℝ) (a α β I_f I_g : ℝ),
      (∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B) ∧
      (∀ B : ℝ, a ≤ B → IntervalIntegrable g volume a B) ∧
      Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 I_g) ∧
      ¬ Tendsto (fun B => ∫ x in a..B, (α * f x + β * g x)) atTop (𝓝 (α * I_f + β * I_g)) := by
  refine ⟨fun _ => 1, fun _ => 0, 0, 1, 0, 0, 0, ?_, ?_, ?_, ?_⟩
  · intro B _; exact intervalIntegrable_const
  · intro B _; exact intervalIntegrable_const
  · simp
  · intro h_tendsto
    have h_eq : (fun B : ℝ => ∫ x in (0 : ℝ)..B, ((1 : ℝ) * 1 + 0 * 0)) = fun B : ℝ => B := by
      ext B
      simp
    rw [h_eq] at h_tendsto
    have h_lim : Tendsto (fun B : ℝ => B) atTop (𝓝 (0 : ℝ)) := by simpa using h_tendsto
    have h_not : ¬ Tendsto (fun B : ℝ => B) atTop (𝓝 (0 : ℝ)) :=
      not_tendsto_nhds_of_tendsto_atTop tendsto_id 0
    exact h_not h_lim

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f g : ℝ → ℝ)
    (a α β I_f I_g : ℝ)
    (hf_int : ∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B)
    (hg_int : ∀ B : ℝ, a ≤ B → IntervalIntegrable g volume a B)
    (hf_lim : Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I_f))
    (hg_lim : Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 I_g)) : True := by
  have _ := hf_int
  have _ := hg_int
  have _ := hf_lim
  have _ := hg_lim
  have _ := (α, β, I_f, I_g)
  fail_if_success
    (have _ :
        ¬ Tendsto (fun B => ∫ x in a..B, (α * f x + β * g x)) atTop (𝓝 (α * I_f + β * I_g)) := by
      aesop)
  fail_if_success
    (have _ :
        ¬ Tendsto (fun B => ∫ x in a..B, (α * f x + β * g x)) atTop (𝓝 (α * I_f + β * I_g)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks.improper_integral_linearity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integral_linearity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.Checks
