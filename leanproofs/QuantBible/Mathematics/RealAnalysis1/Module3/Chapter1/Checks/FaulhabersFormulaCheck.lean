import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.FaulhabersFormula

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.FaulhabersFormula
# Markdown Proof: [[Derivation of Faulhaber's Formulae]]
# Purpose: Kernel-checked sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Sensitivity check — the leading coefficient must be 1/(k+1), not 1.

/--
Demonstrates that for `k = 1`, no polynomial with leading coefficient `1` and degree `2`
agrees with `powerSum 1 n` for all `n : ℕ` (since `powerSum 1 n = n(n+1)/2`).
-/
lemma faulhabers_formula_wrong_leading_coeff_counterexample :
    ¬ (∃ P : Polynomial ℝ,
        P.natDegree = 2 ∧
        P.leadingCoeff = 1 ∧
        ∀ n : ℕ, P.eval (n : ℝ) = powerSum 1 n) := by
  rintro ⟨P, hdeg, hlc, heval⟩
  have h1 : P.eval 1 = 1 := by
    simpa [powerSum] using heval 1
  have h2 : P.eval 2 = 3 := by
    have := heval 2
    norm_num [powerSum, Finset.sum_Icc_succ_top] at this
    exact this
  have h0 : P.eval 0 = 0 := by
    simpa [powerSum] using heval 0
  have h_eq : P = Polynomial.X ^ 2 + Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | 2 =>
      have : P.coeff 2 = P.leadingCoeff := by
        rw [Polynomial.leadingCoeff, hdeg]
      simp [this, hlc]
    | n + 3 =>
      have hgt : P.natDegree < n + 3 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  rw [h_eq] at h0 h1 h2
  simp at h0 h1 h2
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test

example (k : ℕ) : True := by
  have _ := k
  fail_if_success
    (have _ :
        ∃ P : Polynomial ℝ,
          P.natDegree = k + 1 ∧
          P.leadingCoeff = 1 / ((k : ℝ) + 1) ∧
          P.eval 0 = 0 ∧
          ∀ n : ℕ, P.eval (n : ℝ) = powerSum k n := by
      norm_num)
  fail_if_success
    (have _ :
        ∃ P : Polynomial ℝ,
          P.natDegree = k + 1 ∧
          P.leadingCoeff = 1 / ((k : ℝ) + 1) ∧
          P.eval 0 = 0 ∧
          ∀ n : ℕ, P.eval (n : ℝ) = powerSum k n := by
      ring)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.faulhabers_formula_wrong_leading_coeff_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms faulhabers_formula_wrong_leading_coeff_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
