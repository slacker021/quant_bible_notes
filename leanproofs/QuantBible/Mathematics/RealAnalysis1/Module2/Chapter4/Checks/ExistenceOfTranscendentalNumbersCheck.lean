import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.ExistenceOfTranscendentalNumbers

/-!
# Audit File for: ExistenceOfTranscendentalNumbers
# Namespace: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4
# Markdown Proof: [[Proof of the Existence of Transcendental Numbers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples
/--
Demonstrates that removing the uncountability of the ambient space (replacing `ℝ` with `ℚ`)
causes the existence of transcendental numbers over `ℤ` to fail: every rational number is
algebraic over `ℤ`, so the complement `{q : ℚ | Transcendental ℤ q}` is empty.
-/
lemma transcendental_ambient_uncountable_counterexample :
    ({q : ℚ | Transcendental ℤ q} : Set ℚ) = ∅ := by
  ext q
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  intro h_trans
  have h_alg : IsAlgebraic ℤ q := by
    refine ⟨Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num, ?_, ?_⟩
    · intro h_zero
      have h_coeff : (Polynomial.C (q.den : ℤ) * Polynomial.X - Polynomial.C q.num).coeff 1 = 0 := by
        rw [h_zero]
        simp
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
        Polynomial.coeff_C_succ, sub_zero] at h_coeff
      have h_den_ne : (q.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q.den_ne_zero
      exact h_den_ne h_coeff
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      have h_eq : (q.den : ℚ) * q = (q.num : ℚ) := by
        simp [mul_comm]
      have h_cast : (algebraMap ℤ ℚ) (q.den : ℤ) * q - (algebraMap ℤ ℚ) q.num = 0 := by
        change (q.den : ℚ) * q - (q.num : ℚ) = 0
        linarith
      exact h_cast
  exact h_trans h_alg

/--
Demonstrates that removing the countability assumption on the excluded subset `A ⊆ ℝ`
allows a partition `ℝ = A ∪ (ℝ \ A)` whose complement is empty and hence neither uncountable
nor of continuum cardinality.
-/
lemma transcendental_excluded_countable_counterexample :
    ∃ A : Set ℝ,
      A ∪ Aᶜ = Set.univ ∧
      A ∩ Aᶜ = ∅ ∧
      ¬ A.Countable ∧
      Aᶜ = ∅ := by
  refine ⟨Set.univ, Set.union_compl_self Set.univ, Set.inter_compl_self Set.univ, ?_,
    Set.compl_univ⟩
  intro h_cnt
  exact Cardinal.not_countable_real h_cnt

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example : True := by
  fail_if_success
    (have _ : ¬ (∃ t : ℝ, Transcendental ℤ t) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ t : ℝ, Transcendental ℤ t) := by linarith)
  fail_if_success
    (have _ : ¬ (Cardinal.mk {x : ℝ | Transcendental ℤ x} = Cardinal.continuum) := by aesop)
  fail_if_success
    (have _ : ¬ (Cardinal.mk {x : ℝ | Transcendental ℤ x} = Cardinal.continuum) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.transcendental_ambient_uncountable_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transcendental_ambient_uncountable_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks.transcendental_excluded_countable_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transcendental_excluded_countable_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter4.Checks
