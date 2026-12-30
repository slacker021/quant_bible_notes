import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.SecondMeanValueTheorem

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.SecondMeanValueTheorem
# Markdown Proof: [[Proof of the Second Mean-Value Theorem for Integrals]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks

open MeasureTheory intervalIntegral

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the monotonicity hypothesis `h_f_anti` on `f` and exhibits a concrete
-- non-negative continuous function `f` and constant `g` on `[0, 1]` for which
-- Bonnet's decreasing conclusion `∫ f * g = f 0 * ∫ 0..ξ, g` fails for every `ξ ∈ [0, 1]`.
/--
Demonstrates that removing the antitone hypothesis from `second_mvt_bonnet_antitone`
allows a concrete non-negative function `f(x) = x` and `g(x) = 1` on `[0, 1]` where
the conclusion fails because `∫₀¹ x dx = 1/2 ≠ 0 = f(0) · ∫₀^ξ 1 dx`.
-/
lemma second_mvt_bonnet_antitone_sensitivity_counterexample :
    ∃ (f g : ℝ → ℝ) (a b K : ℝ),
      a < b ∧
      0 ≤ K ∧
      IntervalIntegrable g volume a b ∧
      (∀ t ∈ Set.Icc a b, |g t| ≤ K) ∧
      (∀ x ∈ Set.Icc a b, 0 ≤ f x) ∧
      IntervalIntegrable (fun t => f t * g t) volume a b ∧
      ¬ (∃ ξ ∈ Set.Icc a b, ∫ x in a..b, f x * g x = f a * ∫ x in a..ξ, g x) := by
  refine ⟨id, fun _ => 1, 0, 1, 1, by norm_num, by norm_num,
    intervalIntegrable_const, ?_, ?_, ?_, ?_⟩
  · intro t _; norm_num
  · intro x hx; exact hx.1
  · exact continuous_id.mul continuous_const |>.intervalIntegrable 0 1
  · rintro ⟨ξ, _, h_eq⟩
    simp only [id_eq, mul_one, zero_mul] at h_eq
    have h_int : ∫ x in (0 : ℝ)..1, x = 1 / 2 := by
      rw [integral_id]
      norm_num
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (f g : ℝ → ℝ)
    (a b K : ℝ)
    (h_order : a < b)
    (h_K_nonneg : 0 ≤ K)
    (h_int_g : IntervalIntegrable g volume a b)
    (h_bound_g : ∀ t ∈ Set.Icc a b, |g t| ≤ K)
    (h_f_anti : AntitoneOn f (Set.Icc a b))
    (h_f_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (h_int_fg : IntervalIntegrable (fun t => f t * g t) volume a b) : True := by
  have _ := And.intro h_order (And.intro h_K_nonneg (And.intro h_int_g
    (And.intro h_bound_g (And.intro h_f_anti (And.intro h_f_nonneg h_int_fg)))))
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Icc a b, ∫ x in a..b, f x * g x = f a * ∫ x in a..ξ, g x) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ ξ ∈ Set.Icc a b, ∫ x in a..b, f x * g x = f a * ∫ x in a..ξ, g x) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks.second_mvt_bonnet_antitone_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_mvt_bonnet_antitone_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.Checks
