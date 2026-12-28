import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.DivisibilityCharacterizationOfAnnihilatingPolynomials

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.DivisibilityCharacterizationOfAnnihilatingPolynomials
# Markdown Proof: [[Proof of Divisibility Characterization of Annihilating Polynomials]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the minimality premise `h_min` and exhibits a monic annihilating
-- polynomial `pT(z) = z(z - 1)` for `T = 0` on `ℝ` such that `q(z) = z`
-- annihilates `T` yet is not divisible by `pT`.
/--
Demonstrates that removing the minimality premise allows a non-minimal monic
annihilating polynomial `pT = X * (X - 1)` for the zero operator on `ℝ` to fail
to divide the annihilating polynomial `q = X`.
-/
lemma divisibility_characterization_of_annihilating_polynomials_sensitivity_counterexample :
    ∃ (T : Module.End ℝ ℝ) (pT q : Polynomial ℝ),
      pT.Monic ∧
      Polynomial.aeval T pT = 0 ∧
      Polynomial.aeval T q = 0 ∧
      ¬ (pT ∣ q) := by
  let T : Module.End ℝ ℝ := 0
  let pT : Polynomial ℝ := X * (X - 1)
  let q : Polynomial ℝ := X
  have h_pT_monic : pT.Monic :=
    Polynomial.monic_X.mul (Polynomial.monic_X_sub_C (1 : ℝ))
  have h_pT_ann : Polynomial.aeval T pT = 0 := by
    simp [T, pT, map_mul, Polynomial.aeval_X]
  have h_q_ann : Polynomial.aeval T q = 0 := by
    simp [T, q, Polynomial.aeval_X]
  have h_not_dvd : ¬ (pT ∣ q) := by
    intro h_dvd
    have h_le : pT.natDegree ≤ q.natDegree :=
      Polynomial.natDegree_le_of_dvd h_dvd Polynomial.X_ne_zero
    have h_pT_deg : pT.natDegree = 2 := by
      have h1 : (X : Polynomial ℝ) ≠ 0 := Polynomial.X_ne_zero
      have h2 : (X - (1 : Polynomial ℝ)) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℝ)).ne_zero
      rw [Polynomial.natDegree_mul h1 h2,
          show (X - (1 : Polynomial ℝ)) = X - C (1 : ℝ) by simp,
          Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
    have h_q_deg : q.natDegree = 1 := Polynomial.natDegree_X
    omega
  exact ⟨T, pT, q, h_pT_monic, h_pT_ann, h_q_ann, h_not_dvd⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V)
    (pT q : Polynomial F)
    (h_monic : pT.Monic)
    (h_ann : Polynomial.aeval T pT = 0)
    (h_min : ∀ r : Polynomial F, r.Monic → Polynomial.aeval T r = 0 → pT.natDegree ≤ r.natDegree) :
    True := by
  have _ := h_monic
  have _ := h_ann
  have _ := h_min
  fail_if_success
    (have _ : ¬ (Polynomial.aeval T q = 0 ↔ pT ∣ q) := by aesop)
  fail_if_success
    (have _ : ¬ (Polynomial.aeval T q = 0 ↔ pT ∣ q) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.Checks.divisibility_characterization_of_annihilating_polynomials_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divisibility_characterization_of_annihilating_polynomials_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
