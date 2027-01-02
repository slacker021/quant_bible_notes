import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.DoubleIteratedLimits

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.DoubleIteratedLimits
# Markdown Proof: [[Proof of the Consistency of Double and Iterated Limits]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

open QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the hypothesis that `a₂` is a limit point of `E₂`: take `E₁ = univ`, `E₂ = {0}`,
-- `a₁ = a₂ = 0`, `f x₁ x₂ = 0`, `A = 0`, and `φ x₁ = 1`.
-- Then the double limit is 0, the inner limit condition holds vacuously on `E₂ = {0}`,
-- yet `lim_{x₁→0} φ(x₁) ≠ 0`.
/--
Demonstrates that removing `IsLimitPointR E₂ a₂` allows the inner limit predicate
`HasLimitOnR E₂ (f x₁) a₂ (φ x₁)` to hold vacuously for `φ ≡ 1` while the double limit is `0`,
so the iterated limit `HasLimitOnR E₁ φ a₁ 0` fails.
-/
lemma double_iterated_limit_sensitivity_counterexample :
    ∃ (E₁ E₂ : Set ℝ) (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (a₁ a₂ A δ₂ : ℝ),
      ¬ IsLimitPointR E₂ a₂ ∧
      HasDoubleLimitR2 E₁ E₂ f a₁ a₂ A ∧
      0 < δ₂ ∧
      (∀ x₁ ∈ E₁, 0 < |x₁ - a₁| → |x₁ - a₁| < δ₂ →
        HasLimitOnR E₂ (fun x₂ => f x₁ x₂) a₂ (φ x₁)) ∧
      ¬ HasLimitOnR E₁ φ a₁ A := by
  refine ⟨Set.univ, {0}, fun _ _ => 0, fun _ => 1, 0, 0, 0, 1, ?_, ?_, one_pos, ?_, ?_⟩
  · intro h
    obtain ⟨x₂, hx₂, hx₂_pos, _⟩ := h 1 one_pos
    rw [Set.mem_singleton_iff] at hx₂
    subst hx₂
    norm_num at hx₂_pos
  · intro ε hε
    refine ⟨1, one_pos, ?_⟩
    intro _ _ _ _ _ _
    simpa [Real.dist_eq] using hε
  · intro _ _ _ _ ε _
    refine ⟨1, one_pos, ?_⟩
    intro x₂ hx₂ hx₂_pos _
    rw [Set.mem_singleton_iff] at hx₂
    subst hx₂
    norm_num at hx₂_pos
  · intro h
    obtain ⟨δ, hδ, hlim⟩ := h (1 / 2) (by norm_num)
    have h1 := hlim (δ / 2) (Set.mem_univ _)
      (by rw [sub_zero, abs_of_pos (half_pos hδ)]; linarith)
      (by rw [sub_zero, abs_of_pos (half_pos hδ)]; linarith)
    norm_num [Real.dist_eq] at h1

-- Audit 2: Automated-Solver Smoke Test
/--
Verify that the main theorem is not trivially discharged by basic automation alone.
-/
example {Y : Type*} [MetricSpace Y]
    {E₁ E₂ : Set ℝ} {f : ℝ → ℝ → Y} {φ : ℝ → Y}
    {a₁ a₂ : ℝ} {A : Y} {δ₂ : ℝ}
    (ha₂ : IsLimitPointR E₂ a₂)
    (hdouble : HasDoubleLimitR2 E₁ E₂ f a₁ a₂ A)
    (hδ₂ : 0 < δ₂)
    (hφ : ∀ x₁ ∈ E₁, 0 < |x₁ - a₁| → |x₁ - a₁| < δ₂ →
      HasLimitOnR E₂ (fun x₂ => f x₁ x₂) a₂ (φ x₁)) :
    HasLimitOnR E₁ φ a₁ A := by
  fail_if_success simp
  fail_if_success tauto
  exact iterated_limit_eq_double_limit ha₂ hdouble hδ₂ hφ

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
