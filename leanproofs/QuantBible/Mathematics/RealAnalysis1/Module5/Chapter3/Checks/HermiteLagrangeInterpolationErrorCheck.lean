import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.HermiteLagrangeInterpolationError

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.HermiteLagrangeInterpolationError
# Markdown Proof: [[Proof of the Hermite-Lagrange Interpolation Error Formula]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the interpolation premise `h_interp : ∀ i, f (x i) = p (x i)` using `f(s) = 1`, `p(s) = 0`,
-- `n = 0`, `x = ![0]`, `t = 1` on `[0, 1]`. Then `f t - p t = 1 ≠ 0 = (f'(ξ) / 1!) * (1 - 0)`.
/--
Demonstrates that removing the interpolation premise `h_interp : ∀ i, f (x i) = p (x i)` allows
the conclusion of `hermite_lagrange_interpolation_error` to fail on `[0, 1]`.
-/
lemma hermite_lagrange_interpolation_error_sensitivity_counterexample :
    ∃ (a b t : ℝ) (n : ℕ) (x : Fin (n + 1) → ℝ) (f p : ℝ → ℝ),
      StrictMono x ∧
      (∀ i : Fin (n + 1), x i ∈ Set.Icc a b) ∧
      t ∈ Set.Icc a b ∧
      (∀ i : Fin (n + 1), t ≠ x i) ∧
      ContDiff ℝ (n + 1) f ∧
      ContDiff ℝ (n + 1) p ∧
      (∀ s : ℝ, iteratedDeriv (n + 1) p s = 0) ∧
      ¬ ∃ ξ ∈ Set.Ioo a b,
          f t - p t =
            (iteratedDeriv (n + 1) f ξ / (Nat.factorial (n + 1) : ℝ)) *
              ∏ i : Fin (n + 1), (t - x i) := by
  refine ⟨0, 1, 1, 0, ![0], fun _ => 1, fun _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i; fin_cases j; simp at hij
  · intro i; fin_cases i; norm_num
  · norm_num
  · intro i; fin_cases i; norm_num
  · exact contDiff_const
  · exact contDiff_const
  · intro s; simp
  · rintro ⟨ξ, _, hξ⟩
    simp at hξ

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (a b t : ℝ)
    (n : ℕ)
    (x : Fin (n + 1) → ℝ)
    (f p : ℝ → ℝ)
    (hx_mono : StrictMono x)
    (hx_mem : ∀ i : Fin (n + 1), x i ∈ Set.Icc a b)
    (ht_mem : t ∈ Set.Icc a b)
    (ht_ne : ∀ i : Fin (n + 1), t ≠ x i)
    (hf_smooth : ContDiff ℝ (n + 1) f)
    (hp_smooth : ContDiff ℝ (n + 1) p)
    (hp_deg : ∀ s : ℝ, iteratedDeriv (n + 1) p s = 0)
    (h_interp : ∀ i : Fin (n + 1), f (x i) = p (x i)) : True := by
  have _ : StrictMono x ∧
      (∀ i : Fin (n + 1), x i ∈ Set.Icc a b) ∧
      t ∈ Set.Icc a b ∧
      (∀ i : Fin (n + 1), t ≠ x i) ∧
      ContDiff ℝ (n + 1) f ∧
      ContDiff ℝ (n + 1) p ∧
      (∀ s : ℝ, iteratedDeriv (n + 1) p s = 0) ∧
      (∀ i : Fin (n + 1), f (x i) = p (x i)) :=
    ⟨hx_mono, hx_mem, ht_mem, ht_ne, hf_smooth, hp_smooth, hp_deg, h_interp⟩
  fail_if_success
    (have _ : ¬ ∃ ξ ∈ Set.Ioo a b,
        f t - p t =
          (iteratedDeriv (n + 1) f ξ / (Nat.factorial (n + 1) : ℝ)) *
            ∏ i : Fin (n + 1), (t - x i) := by
      aesop)
  fail_if_success
    (have _ : ¬ ∃ ξ ∈ Set.Ioo a b,
        f t - p t =
          (iteratedDeriv (n + 1) f ξ / (Nat.factorial (n + 1) : ℝ)) *
            ∏ i : Fin (n + 1), (t - x i) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.hermite_lagrange_interpolation_error_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hermite_lagrange_interpolation_error_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
