import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.RankTightDegreeBoundAndTwoDimensionalMinimalPolynomial

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.RankTightDegreeBoundAndTwoDimensionalMinimalPolynomial
# Markdown Proof: [[Proof of Rank-Tight Degree Bound and Two-Dimensional Minimal Polynomial]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the minimality premise in `IsMinimalPoly T pT` and exhibits a non-minimal
-- monic annihilating polynomial `pT(z) = z²` for `T = 0` on `ℝ`, whose degree `2`
-- strictly exceeds `1 + finrank (range T) = 1 + 0 = 1`.
/--
Demonstrates that removing the minimality premise from `IsMinimalPoly` allows a
non-minimal monic annihilating polynomial `pT = X ^ 2` for `T = 0` on `ℝ` to
violate the rank-tight bound `pT.natDegree ≤ 1 + finrank (range T)`.
-/
lemma rank_tight_degree_bound_sensitivity_counterexample :
    ∃ (T : Module.End ℝ ℝ) (pT : Polynomial ℝ),
      pT.Monic ∧
      Polynomial.aeval T pT = 0 ∧
      ¬ (pT.natDegree ≤ 1 + Module.finrank ℝ (LinearMap.range T)) := by
  let T : Module.End ℝ ℝ := 0
  let pT : Polynomial ℝ := X ^ 2
  have h_monic : pT.Monic := Polynomial.monic_X_pow 2
  have h_ann : Polynomial.aeval T pT = 0 := by
    simp [T, pT, map_pow, Polynomial.aeval_X]
  have h_range : LinearMap.range T = ⊥ := by
    simp [T]
  have h_finrank : Module.finrank ℝ (LinearMap.range T) = 0 := by
    rw [h_range, finrank_bot]
  have h_deg : pT.natDegree = 2 := Polynomial.natDegree_X_pow 2
  refine ⟨T, pT, h_monic, h_ann, ?_⟩
  omega

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V)
    (pT : Polynomial F)
    (hp : IsMinimalPoly T pT) :
    True := by
  have _ := hp
  fail_if_success
    (have _ : ¬ (pT.natDegree ≤ 1 + Module.finrank F (LinearMap.range T)) := by aesop)
  fail_if_success
    (have _ : ¬ (pT.natDegree ≤ 1 + Module.finrank F (LinearMap.range T)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.Checks.rank_tight_degree_bound_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_tight_degree_bound_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
