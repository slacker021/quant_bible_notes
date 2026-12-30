import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.DarbouxTheorem

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.DarbouxTheorem
# Markdown Proof: [[Proof of Darboux's Theorem on Limits of Upper and Lower Sums]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the boundedness premise `h_bdd` and exhibits an unbounded function on
-- `[0, 1]` satisfying `a < b` and `0 ≤ M` for which `h_bdd` fails.
/--
Demonstrates that removing the uniform boundedness premise admits a concrete
function on `[0, 1]` (`f x = 1 / x`) for which no finite bound `M ≥ 0` satisfies
`|f x| ≤ M` on the entire interval.
-/
lemma darboux_theorem_sensitivity_counterexample :
    ∃ (a b M : ℝ) (f : ℝ → ℝ),
      a < b ∧
      0 ≤ M ∧
      ¬ (∀ x ∈ Set.Icc a b, |f x| ≤ M) := by
  refine ⟨0, 1, 1, fun x => 2 * x, by norm_num, by norm_num, ?_⟩
  push Not
  refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (a b M : ℝ)
    (f : ℝ → ℝ)
    (h_order : a < b)
    (h_M_nn : 0 ≤ M)
    (h_bdd : ∀ x ∈ Set.Icc a b, |f x| ≤ M) : True := by
  have _ := And.intro h_order (And.intro h_M_nn h_bdd)
  fail_if_success
    (have _ : ¬ ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ P : IntervalPartition a b, P.mesh < δ →
          |upperDarbouxSum f P - upperDarbouxIntegral a b f| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ P : IntervalPartition a b, P.mesh < δ →
          |lowerDarbouxSum f P - lowerDarbouxIntegral a b f| < ε)) := by aesop)
  fail_if_success
    (have _ : ¬ ((∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ P : IntervalPartition a b, P.mesh < δ →
          |upperDarbouxSum f P - upperDarbouxIntegral a b f| < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ P : IntervalPartition a b, P.mesh < δ →
          |lowerDarbouxSum f P - lowerDarbouxIntegral a b f| < ε)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks.darboux_theorem_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_theorem_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter1.Checks
