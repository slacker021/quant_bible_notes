import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.CompanionMatrixRealizationOfMonicPolynomials

/-!
# Audit File for: CompanionMatrixRealizationOfMonicPolynomials
# Markdown Proof: [[Proof of Companion Matrix Realization of Monic Polynomials]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `Monic` hypothesis on `p`: if `p = 2 * X` (non-monic of degree 1),
-- then `IsMinimalPoly (companionEnd 1 p) p` fails because `IsMinimalPoly` requires `p.Monic`.
/--
Demonstrates that removing the `Monic` hypothesis breaks the conclusion: for `n = 1` over `ℝ`
and `p = 2 * X`, `p.natDegree = 1` yet `¬ IsMinimalPoly (companionEnd 1 p) p`.
-/
lemma companion_matrix_non_monic_counterexample :
    ∃ (p : Polynomial ℝ),
      p.natDegree = 1 ∧
      ¬ p.Monic ∧
      ¬ IsMinimalPoly (companionEnd 1 p) p := by
  let p : Polynomial ℝ := 2 * Polynomial.X
  have hdeg : p.natDegree = 1 := by
    rw [Polynomial.natDegree_mul (by norm_num) Polynomial.X_ne_zero,
      Polynomial.natDegree_ofNat, Polynomial.natDegree_X, zero_add]
  have hnot_monic : ¬ p.Monic := by
    intro hm
    have hlc : p.coeff 1 = 1 := by rw [← hdeg]; exact hm.coeff_natDegree
    simp [p, Polynomial.coeff_X] at hlc
  exact ⟨p, hdeg, hnot_monic, fun h => hnot_monic h.1⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    (n : ℕ) (hn : 0 < n)
    (p : Polynomial F) (hp : p.Monic) (hdeg : p.natDegree = n) : True := by
  have _ := hn
  have _ := hp
  have _ := hdeg
  fail_if_success
    (have _ : ¬ IsMinimalPoly (companionEnd n p) p := by aesop)
  fail_if_success
    (have _ : ¬ IsMinimalPoly (companionEnd n p) p := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.Checks.companion_matrix_non_monic_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms companion_matrix_non_monic_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
