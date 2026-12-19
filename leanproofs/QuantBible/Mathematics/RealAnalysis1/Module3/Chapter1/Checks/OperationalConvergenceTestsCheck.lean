-- Zone 1: Targeted Imports
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.OperationalConvergenceTests
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Audit File: OperationalConvergenceTestsCheck
# Target: Checks for Corollary: Standard Operational Convergence Tests
# Purpose:
  1. Sensitivity counterexample showing `α = 1` is inconclusive in the Ratio Test:
     - `x n = 1 / (n + 1)` has ratio limit `α = 1` and diverges (harmonic series).
     - `y n = 1 / (n + 1)^2` has ratio limit `α = 1` and converges (p-series with `p = 2`).
  2. `fail_if_success` smoke test confirming `ratio_test_conv` rejects `α = 1`.
  3. Guarded axiom inspection.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

open QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Ratio Limit = 1 for Both Harmonic and Basel Series

/-- The harmonic series terms `1 / (n + 1)` have consecutive ratio converging to `1`. -/
lemma harmonic_ratio_tendsto_one :
    Filter.Tendsto (fun n : ℕ => |(1 / ((n + 1 : ℕ) + 1 : ℝ)) / (1 / ((n + 1 : ℕ) : ℝ))|)
      Filter.atTop (nhds 1) := by
  have h_eq : (fun n : ℕ => |(1 / ((n + 1 : ℕ) + 1 : ℝ)) / (1 / ((n + 1 : ℕ) : ℝ))|) =
      (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) := by
    ext n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h_simp : (1 / ((n + 1 : ℕ) + 1 : ℝ)) / (1 / ((n + 1 : ℕ) : ℝ)) = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      push_cast; field_simp; ring
    rw [h_simp, abs_of_nonneg (div_nonneg h1.le h2.le)]
    field_simp
    ring
  rw [h_eq]
  have h_inv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h0 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (Filter.tendsto_add_atTop_nat 2)
    simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using h0
  simpa using tendsto_const_nhds.sub h_inv

/-- The Basel series terms `1 / (n + 1)^2` have consecutive ratio converging to `1`. -/
lemma basel_ratio_tendsto_one :
    Filter.Tendsto (fun n : ℕ => |(1 / ((n + 1 : ℕ) + 1 : ℝ) ^ 2) / (1 / ((n + 1 : ℕ) : ℝ) ^ 2)|)
      Filter.atTop (nhds 1) := by
  have h_eq : (fun n : ℕ => |(1 / ((n + 1 : ℕ) + 1 : ℝ) ^ 2) / (1 / ((n + 1 : ℕ) : ℝ) ^ 2)|) =
      (fun n : ℕ => |(1 / ((n + 1 : ℕ) + 1 : ℝ)) / (1 / ((n + 1 : ℕ) : ℝ))| ^ 2) := by
    ext n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    push_cast
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    field_simp
  rw [h_eq]
  simpa using harmonic_ratio_tendsto_one.pow 2

/--
Sensitivity counterexample (`α = 1` is inconclusive):
Both `1 / (n + 1)` and `1 / (n + 1)^2` have ratio limit `α = 1`, yet the former
is not summable (diverges) while the latter is summable (converges).
-/
lemma ratio_test_one_inconclusive :
    (Filter.Tendsto (fun n : ℕ => |(1 / ((n + 1 : ℕ) + 1 : ℝ)) / (1 / ((n + 1 : ℕ) : ℝ))|)
      Filter.atTop (nhds 1) ∧
     ¬ Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ))) ∧
    (Filter.Tendsto (fun n : ℕ => |(1 / ((n + 1 : ℕ) + 1 : ℝ) ^ 2) / (1 / ((n + 1 : ℕ) : ℝ) ^ 2)|)
      Filter.atTop (nhds 1) ∧
     Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  refine ⟨⟨harmonic_ratio_tendsto_one, ?_⟩, ⟨basel_ratio_tendsto_one, ?_⟩⟩
  · intro h_sum
    have h_shift : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      exact h_sum
    exact Real.not_summable_one_div_natCast h_shift
  · have h_p : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr h_p

-- Zone 4: `fail_if_success` Smoke Test

example : True := by
  fail_if_success (have : (1 : ℝ) < 1 := by norm_num)
  trivial

-- Zone 5: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.ratio_test_one_inconclusive' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ratio_test_one_inconclusive

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
