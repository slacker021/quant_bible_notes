import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.TraceOfSpecialOperators

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module8.Chapter4.TraceOfSpecialOperators
# Markdown Proof: [[Proof of Trace of Nilpotent, Projection, Dual, and Adjoint Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nilpotency premise from `trace_of_nilpotent` and exhibits the identity operator
-- on `ℂ × ℂ`, whose trace is `2 ≠ 0`.
/--
Demonstrates that removing the nilpotency hypothesis permits an operator on a nontrivial
finite-dimensional complex vector space with nonzero trace.
-/
lemma trace_of_nilpotent_sensitivity_counterexample :
    ∃ (T : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)),
      ¬ IsNilpotent T ∧
      LinearMap.trace ℂ (ℂ × ℂ) T ≠ 0 := by
  refine ⟨LinearMap.id, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    have h1 := congr_arg (fun f : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) => (f (1, 0)).1) hk
    simp at h1
  · rw [LinearMap.trace_id]
    norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (N : V →ₗ[F] V)
    (h_nilp : IsNilpotent N) : True := by
  have _ := h_nilp
  fail_if_success
    (have _ : LinearMap.trace F V N ≠ 0 := by aesop)
  fail_if_success
    (have _ : LinearMap.trace F V N ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.Checks.trace_of_nilpotent_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_nilpotent_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module8.Chapter4.Checks
