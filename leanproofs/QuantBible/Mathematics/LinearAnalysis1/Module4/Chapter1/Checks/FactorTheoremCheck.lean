import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.FactorTheorem

/-!
# Audit File for: FactorTheorem
# Markdown Proof: [[Proof of the Factor Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (`p = X^2 + 1` at `r = 0` over `ℚ`)
  and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- When `p.eval r ≠ 0`, no polynomial `q` of degree `m - 1` satisfies `p = (X - C r) * q`.
/--
Demonstrates that removing the root premise `p.eval r = 0` from the forward direction
of `factor_theorem` fails for `p(X) = X^2 + 1` at `r = 0` over `ℚ`.
-/
lemma non_root_no_linear_factor_counterexample :
    ∃ (p : Polynomial ℚ) (r : ℚ),
      p.natDegree = 2 ∧
      p.eval r ≠ 0 ∧
      ¬ ∃ q : Polynomial ℚ, q.natDegree = 1 ∧ p = (X - C r) * q := by
  refine ⟨X ^ 2 + 1, 0, ?_, ?_, ?_⟩
  · compute_degree!
  · simp [eval_add, eval_pow, eval_X, eval_one]
  · intro h_ex
    have h_deg : (X ^ 2 + 1 : Polynomial ℚ).natDegree = 2 := by compute_degree!
    have h_root : (X ^ 2 + 1 : Polynomial ℚ).eval 0 = 0 :=
      (factor_theorem (X ^ 2 + 1 : Polynomial ℚ) 0 h_deg (by omega)).mpr h_ex
    simp [eval_add, eval_pow, eval_X, eval_one] at h_root

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {m : ℕ}
    (p : Polynomial F)
    (r : F)
    (h_deg : p.natDegree = m)
    (h_m : m ≥ 1) : True := by
  have _ := h_deg
  have _ := h_m
  have _ := r
  fail_if_success
    (have _ : ¬ (p.eval r = 0 → ∃ q : Polynomial F, q.natDegree = m - 1 ∧ p = (X - C r) * q) := by
      aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.non_root_no_linear_factor_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_root_no_linear_factor_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
