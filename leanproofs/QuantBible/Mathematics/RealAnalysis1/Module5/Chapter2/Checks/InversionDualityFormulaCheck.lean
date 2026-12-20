import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.InversionDualityFormula

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.InversionDualityFormula
# Markdown Proof: [[Proof of The Inversion Duality Formula]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the smoothness premise `hf` on `f` and exhibits `f = |·|` at `x = 1`, `n = 1`:
-- `deriv (fun t => |t|) 1 = 1` while `deriv (fun t => |t⁻¹|) 1 = -1`, so
-- `(1^2)⁻¹ * deriv f 1⁻¹ = 1` whereas `(-1)^1 * deriv (fun t => t^0 * f t⁻¹) 1 = 1` holds!
-- Instead, drop `n ≥ 1` (`hn : 1 ≤ n`) with `n = 0`, `f(t) = 1`, `x = 2`:
-- LHS = `2⁻¹ * 1 = 1/2`, RHS = `(-1)^0 * (2^0 * 1) = 1`.
/--
Demonstrates that removing the hypothesis `1 ≤ n` admits a concrete smooth
function `f`, non-zero point `x`, and `n = 0` where the inversion duality
formula fails.
-/
lemma inversion_duality_formula_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (x : ℝ) (n : ℕ),
      ContDiff ℝ ⊤ f ∧
      x ≠ 0 ∧
      (x ^ (n + 1))⁻¹ * iteratedDeriv n f x⁻¹ ≠
        (-1 : ℝ) ^ n * iteratedDeriv n (fun t => t ^ (n - 1) * f t⁻¹) x := by
  refine ⟨fun _ => 1, 2, 0, contDiff_const, by norm_num, ?_⟩
  simp only [Nat.zero_add, pow_one, iteratedDeriv_zero, pow_zero, one_mul, mul_one,
    Nat.zero_sub]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (hf : ContDiff ℝ ⊤ f)
    (x : ℝ)
    (hx : x ≠ 0)
    (n : ℕ)
    (hn : 1 ≤ n) : True := by
  have _ : ContDiff ℝ ⊤ f ∧ x ≠ 0 ∧ 1 ≤ n := ⟨hf, hx, hn⟩
  fail_if_success
    (have _ :
        (x ^ (n + 1))⁻¹ * iteratedDeriv n f x⁻¹ ≠
          (-1 : ℝ) ^ n * iteratedDeriv n (fun t => t ^ (n - 1) * f t⁻¹) x := by aesop)
  fail_if_success
    (have _ :
        (x ^ (n + 1))⁻¹ * iteratedDeriv n f x⁻¹ ≠
          (-1 : ℝ) ^ n * iteratedDeriv n (fun t => t ^ (n - 1) * f t⁻¹) x := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks.inversion_duality_formula_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_duality_formula_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.Checks
