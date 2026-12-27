import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.OddDegreeRealZero

/-!
# Audit File for: OddDegreeRealZero
# Markdown Proof: [[Proof of Existence of a Real Zero for Odd-Degree Real Polynomials]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (`p = X^2 + 1` has even degree
  and no real root) and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Removing the odd-degree premise fails for `p(X) = X^2 + 1` over `ℝ`.
/--
Demonstrates that removing the odd-degree premise `Odd p.natDegree` from `odd_degree_real_zero`
fails for `p(X) = X^2 + 1` over `ℝ`, which has even degree `2` and no real root.
-/
lemma even_degree_no_real_zero_counterexample :
    ∃ p : Polynomial ℝ,
      p.natDegree = 2 ∧
      ¬ Odd p.natDegree ∧
      ¬ ∃ x : ℝ, p.eval x = 0 := by
  refine ⟨X ^ 2 + 1, ?_, ?_, ?_⟩
  · compute_degree!
  · have h_deg : (X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by compute_degree!
    rw [h_deg]
    rintro ⟨k, hk⟩
    omega
  · rintro ⟨x, hx⟩
    simp only [eval_add, eval_pow, eval_X, eval_one] at hx
    nlinarith [sq_nonneg x]

-- Audit 2: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.even_degree_no_real_zero_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms even_degree_no_real_zero_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
