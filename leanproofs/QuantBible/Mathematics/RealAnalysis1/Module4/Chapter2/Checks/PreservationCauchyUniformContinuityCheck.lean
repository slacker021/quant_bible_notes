import QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.PreservationCauchyUniformContinuity

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.PreservationCauchyUniformContinuity
# Markdown Proof: [[Proof of Preservation of Cauchy Sequences Under Uniform Continuity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops uniform continuity `h_uc` and exhibits `f(x) = 1 / x` on `E = (0, 1)` together with the
-- Cauchy sequence `x(n) = 1 / (n + 2)` in `E` (the `n ≥ 1` indexing of `1 / (n + 1)`), whose
-- image `f(x(n)) = n + 2` is not Cauchy.
/--
Demonstrates that removing uniform continuity admits a concrete function `f(t) = 1 / t` on
the open interval `(0, 1)` and a Cauchy sequence `x(n) = 1 / (n + 2)` contained in `(0, 1)`
whose image sequence is not Cauchy.
-/
lemma preservation_cauchy_uniform_continuity_sensitivity_counterexample :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ),
      (∀ n, x n ∈ E) ∧
      (∀ n, x n ≠ 0) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → |x m - x n| < ε) ∧
      ¬ (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → |f (x m) - f (x n)| < ε) := by
  refine ⟨Set.Ioo (0 : ℝ) 1, fun t => 1 / t, fun n => 1 / ((n : ℝ) + 2), ?_, ?_, ?_, ?_⟩
  · -- Domain membership: `0 < 1 / (n + 2) < 1` for every `n : ℕ`.
    intro n
    have h_den_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h_den_gt : (1 : ℝ) < (n : ℝ) + 2 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    constructor
    · positivity
    · exact (div_lt_one h_den_pos).mpr h_den_gt
  · -- Total-function domain guard: `1 / (n + 2) ≠ 0` for every `n : ℕ`.
    intro n
    have h_den_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    exact ne_of_gt (one_div_pos.mpr h_den_pos)
  · -- Cauchy property of `x(n) = 1 / (n + 2)`.
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, ?_⟩
    intro m n hm hn
    have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hm_ge : (N : ℝ) + 2 ≤ (m : ℝ) + 2 := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hn_ge : (N : ℝ) + 2 ≤ (n : ℝ) + 2 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have h_xm_le : 1 / ((m : ℝ) + 2) ≤ 1 / ((N : ℝ) + 2) :=
      one_div_le_one_div_of_le hN_pos hm_ge
    have h_xn_le : 1 / ((n : ℝ) + 2) ≤ 1 / ((N : ℝ) + 2) :=
      one_div_le_one_div_of_le hN_pos hn_ge
    have h_bound : 2 / ((N : ℝ) + 2) < ε := by
      have h_mul : 2 < ε * (N : ℝ) := by
        have h := (div_lt_iff₀ hε).mp hN
        linarith
      rw [div_lt_iff₀ hN_pos]
      linarith
    calc
      |1 / ((m : ℝ) + 2) - 1 / ((n : ℝ) + 2)|
          ≤ |1 / ((m : ℝ) + 2)| + |1 / ((n : ℝ) + 2)| := abs_sub _ _
      _ = 1 / ((m : ℝ) + 2) + 1 / ((n : ℝ) + 2) := by
          rw [abs_of_pos (one_div_pos.mpr hm_pos), abs_of_pos (one_div_pos.mpr hn_pos)]
      _ ≤ 1 / ((N : ℝ) + 2) + 1 / ((N : ℝ) + 2) := by linarith
      _ = 2 / ((N : ℝ) + 2) := by ring
      _ < ε := h_bound
  · -- Non-Cauchy image sequence: `f(x(n)) = n + 2`, so consecutive terms differ by `1`.
    intro h_img_cauchy
    obtain ⟨N, hN⟩ := h_img_cauchy 1 (by norm_num)
    have h_step : |1 / (1 / (((N + 1 : ℕ) : ℝ) + 2)) - 1 / (1 / ((N : ℝ) + 2))| < 1 :=
      hN (N + 1) N (Nat.le_succ N) le_rfl
    have h_simp :
        |1 / (1 / (((N + 1 : ℕ) : ℝ) + 2)) - 1 / (1 / ((N : ℝ) + 2))| = 1 := by
      have h_lhs : 1 / (1 / (((N + 1 : ℕ) : ℝ) + 2)) = (N : ℝ) + 3 := by
        push_cast
        rw [one_div_one_div]
        ring
      have h_rhs : 1 / (1 / ((N : ℝ) + 2)) = (N : ℝ) + 2 := by
        rw [one_div_one_div]
      rw [h_lhs, h_rhs]
      norm_num
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x : ℕ → ℝ)
    (h_uc : ∀ ε > 0, ∃ δ > 0, ∀ x' ∈ E, ∀ x'' ∈ E, |x' - x''| < δ → |f x' - f x''| < ε)
    (h_mem : ∀ n, x n ∈ E)
    (h_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → |x m - x n| < ε) : True := by
  have _ := h_uc
  have _ := h_mem
  have _ := h_cauchy
  fail_if_success
    (have _ : ¬ (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → |f (x m) - f (x n)| < ε) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → |f (x m) - f (x n)| < ε) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks.preservation_cauchy_uniform_continuity_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms preservation_cauchy_uniform_continuity_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.Checks
