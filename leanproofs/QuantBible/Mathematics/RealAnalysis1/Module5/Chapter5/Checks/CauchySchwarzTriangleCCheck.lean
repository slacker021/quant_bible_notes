import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchySchwarzTriangleC

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchySchwarzTriangleC
# Markdown Proof: [[Proof of Cauchy-Schwarz and Triangle Inequalities in C]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `∃ k ∈ s, v k ≠ 0` premise from `cauchy_schwarz_c_eq_iff` and exhibits
-- `u = ![1, 0]`, `v = ![0, 0]` on `Fin 2` where equality holds (`0 = 0`) yet `u` is not
-- a scalar multiple of `v`.
/--
Demonstrates that removing `∃ k ∈ s, v k ≠ 0` from `cauchy_schwarz_c_eq_iff` breaks the
forward implication: equality holds trivially when `v = 0`, even when `u` is not a scalar
multiple of `v`.
-/
lemma cauchy_schwarz_c_eq_iff_sensitivity_counterexample :
    ∃ (s : Finset (Fin 2)) (u v : Fin 2 → ℂ),
      ‖∑ k ∈ s, u k * starRingEnd ℂ (v k)‖ ^ 2 =
        (∑ k ∈ s, ‖u k‖ ^ 2) * (∑ k ∈ s, ‖v k‖ ^ 2) ∧
      ¬ ∃ lam : ℂ, ∀ k ∈ s, u k = lam * v k := by
  refine ⟨Finset.univ, ![1, 0], ![0, 0], ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · rintro ⟨lam, hlam⟩
    have h0 := hlam 0 (Finset.mem_univ 0)
    simp at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example {ι : Type*} (s : Finset ι) (u v : ι → ℂ) : True := by
  have _ : (s, u, v) = (s, u, v) := rfl
  fail_if_success
    (have _ :
        ¬ (‖∑ k ∈ s, u k * starRingEnd ℂ (v k)‖ ^ 2 ≤
          (∑ k ∈ s, ‖u k‖ ^ 2) * (∑ k ∈ s, ‖v k‖ ^ 2)) := by
      aesop)
  fail_if_success
    (have _ :
        ¬ (‖∑ k ∈ s, u k * starRingEnd ℂ (v k)‖ ^ 2 ≤
          (∑ k ∈ s, ‖u k‖ ^ 2) * (∑ k ∈ s, ‖v k‖ ^ 2)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.Checks.cauchy_schwarz_c_eq_iff_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_c_eq_iff_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.Checks
