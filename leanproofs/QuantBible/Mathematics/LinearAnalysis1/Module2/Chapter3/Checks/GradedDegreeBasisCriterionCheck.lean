import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.GradedDegreeBasisCriterion

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module2.Chapter3.GradedDegreeBasisCriterion
# Markdown Proof: [[Proof of Graded-Degree Basis Criterion for Polynomial Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the exact-degree premise `∀ k, (p k : Polynomial ℝ).degree = k.val`
-- and exhibits two constant polynomials in `degreeLT ℝ 2` that fail to be linearly independent.
/--
Demonstrates that removing the graded-degree premise admits a family of two
polynomials in `Polynomial.degreeLT ℝ 2` that fails to form a basis.
-/
lemma graded_degree_basis_criterion_sensitivity_counterexample :
    ∃ (p : Fin 2 → Polynomial.degreeLT ℝ 2),
      ¬ (LinearIndependent ℝ p ∧ Submodule.span ℝ (Set.range p) = ⊤) := by
  let q0 : Polynomial.degreeLT ℝ 2 :=
    ⟨1, Polynomial.mem_degreeLT.mpr <| by
      rw [Polynomial.degree_one]; exact WithBot.coe_lt_coe.mpr (by norm_num)⟩
  let p : Fin 2 → Polynomial.degreeLT ℝ 2 := fun _ => q0
  refine ⟨p, ?_⟩
  intro ⟨h_li, _⟩
  have h_sum : ∑ k : Fin 2, (if k = 0 then (1 : ℝ) else -1) • p k = 0 := by
    rw [Fin.sum_univ_two]
    simp [p]
  have h_zero :=
    (Fintype.linearIndependent_iff.mp h_li) (fun k => if k = 0 then (1 : ℝ) else -1) h_sum 0
  norm_num at h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    (m : ℕ)
    (p : Fin (m + 1) → Polynomial.degreeLT F (m + 1))
    (h_deg : ∀ k : Fin (m + 1), (p k : Polynomial F).degree = (k.val : WithBot ℕ)) : True := by
  let _ := m
  let _ := p
  have _ := h_deg
  fail_if_success
    (have _ : ¬ (LinearIndependent F p ∧ Submodule.span F (Set.range p) = ⊤) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearIndependent F p ∧ Submodule.span F (Set.range p) = ⊤) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.Checks.graded_degree_basis_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms graded_degree_basis_criterion_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module2.Chapter3.Checks
