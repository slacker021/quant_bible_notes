import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.HigherOrderTaylorJetExtrema

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.HigherOrderTaylorJetExtrema
# Markdown Proof: [[Proof of Higher-Order Taylor Jet Criterion for Local Extrema]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the vanishing lower-order derivatives hypothesis `h_vanish` for `n = 2`,
-- `x₀ = 0`, `δ = 1`, and `f x = x + x ^ 2`:
-- `f''(0) = 2 > 0`, yet `f'(0) = 1 ≠ 0`, so `0` is NOT a strict local minimum.
/--
Demonstrates that dropping the vanishing lower-order derivatives premise allows the
conclusion of `higher_order_taylor_jet_even_pos_strict_local_min` to fail for `n = 2`,
`x₀ = 0`, `δ = 1`, and `f x = x + x ^ 2`.
-/
lemma higher_order_taylor_jet_extrema_sensitivity_counterexample :
    ∃ (n : ℕ) (f : ℝ → ℝ) (x₀ δ : ℝ),
      2 ≤ n ∧
      Even n ∧
      0 < δ ∧
      (∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x₀ - δ) (x₀ + δ))) ∧
      0 < iteratedDeriv n f x₀ ∧
      ¬ ∃ δ₀ ∈ Set.Ioo 0 δ, ∀ x, x ≠ x₀ → |x - x₀| < δ₀ → f x₀ < f x := by
  refine ⟨2, fun x => x + x ^ 2, 0, 1, by omega, by decide, by norm_num, ?_, ?_, ?_⟩
  · intro k _
    have hcd : ContDiff ℝ ⊤ (fun x : ℝ => x + x ^ 2) := contDiff_id.add (contDiff_id.pow 2)
    exact (hcd.differentiable_iteratedDeriv k (by simp)).differentiableOn
  · rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun x : ℝ => x + x ^ 2) = fun x : ℝ => 1 + 2 * x := by
      ext x
      have h := (hasDerivAt_id x).add (hasDerivAt_pow 2 x)
      simpa using h.deriv
    rw [hd]
    have hd2 : deriv (fun x : ℝ => 1 + 2 * x) 0 = 2 := by
      have h := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id (0 : ℝ)).const_mul 2)
      simpa using h.deriv
    rw [hd2]
    norm_num
  · rintro ⟨δ₀, ⟨hδ₀_pos, _⟩, hstrict⟩
    let x : ℝ := -min (δ₀ / 2) (1 / 2)
    have hx_ne : x ≠ 0 := by
      dsimp [x]
      have : 0 < min (δ₀ / 2) (1 / 2) := by positivity
      linarith
    have hx_abs : |x - 0| < δ₀ := by
      dsimp [x]
      rw [sub_zero, abs_neg, abs_of_pos (by positivity : 0 < min (δ₀ / 2) (1 / 2))]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hlt := hstrict x hx_ne hx_abs
    dsimp [x] at hlt
    have hmin_pos : 0 < min (δ₀ / 2) (1 / 2) := by positivity
    have hmin_le : min (δ₀ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    nlinarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (f : ℝ → ℝ) (x₀ δ : ℝ) (hδ : 0 < δ)
    (h_diff : ∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (h_vanish : ∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0)
    (h_pos : 0 < iteratedDeriv n f x₀) : True := by
  have _ : 2 ≤ n ∧ Even n ∧ 0 < δ ∧
      (∀ k < n, DifferentiableOn ℝ (iteratedDeriv k f) (Set.Ioo (x₀ - δ) (x₀ + δ))) ∧
      (∀ k, 1 ≤ k → k < n → iteratedDeriv k f x₀ = 0) ∧
      0 < iteratedDeriv n f x₀ :=
    ⟨hn, heven, hδ, h_diff, h_vanish, h_pos⟩
  fail_if_success
    (have _ : ¬ ∃ δ₀ ∈ Set.Ioo 0 δ, ∀ x, x ≠ x₀ → |x - x₀| < δ₀ → f x₀ < f x := by
      aesop)
  fail_if_success
    (have _ : ¬ ∃ δ₀ ∈ Set.Ioo 0 δ, ∀ x, x ≠ x₀ → |x - x₀| < δ₀ → f x₀ < f x := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.higher_order_taylor_jet_extrema_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms higher_order_taylor_jet_extrema_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
