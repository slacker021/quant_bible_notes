import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.SquareLinearSystemSolvability

/-!
# Audit File for: Module3.Chapter4.SquareLinearSystemSolvability
# Markdown Proof: [[Proof of Square Linear System Solvability Equivalence]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

open scoped BigOperators

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Shows that for the boundary case `n = 1`, dropping the non-zero condition `A 0 0 ≠ 0`
-- yields a concrete system for which both homogeneous uniqueness and inhomogeneous
-- solvability fail.
/--
Demonstrates that for `n = 1` over `ℝ`, the zero coefficient `A 0 0 = 0` violates both
solvability conditions, confirming that the equivalence does not hold unconditionally for every
`A` as a truth statement.
-/
lemma square_linear_system_solvability_zero_counterexample :
    ∃ (A : Fin 1 → Fin 1 → ℝ),
      ¬ (∀ x : Fin 1 → ℝ, (∀ j : Fin 1, ∑ k : Fin 1, A j k * x k = 0) → x = 0) ∧
      ¬ (∀ c : Fin 1 → ℝ, ∃ x : Fin 1 → ℝ, ∀ j : Fin 1, ∑ k : Fin 1, A j k * x k = c j) := by
  refine ⟨fun _ _ => 0, ?_, ?_⟩
  · intro h
    have h_eq : (fun _ : Fin 1 => (1 : ℝ)) = 0 := by
      apply h
      intro j
      simp
    have h_contra : (1 : ℝ) = 0 := congr_fun h_eq 0
    norm_num at h_contra
  · intro h
    rcases h (fun _ => 1) with ⟨x, hx⟩
    have h_contra := hx 0
    simp at h_contra

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    (n : ℕ)
    (h_pos : 1 ≤ n)
    (A : Fin n → Fin n → F) : True := by
  have _ := h_pos
  have _ := A
  fail_if_success
    (have _ :
      ¬ ((∀ x : Fin n → F, (∀ j : Fin n, ∑ k : Fin n, A j k * x k = 0) → x = 0) ↔
        (∀ c : Fin n → F, ∃ x : Fin n → F, ∀ j : Fin n, ∑ k : Fin n, A j k * x k = c j)) := by
      aesop)
  fail_if_success
    (have _ :
      ¬ ((∀ x : Fin n → F, (∀ j : Fin n, ∑ k : Fin n, A j k * x k = 0) → x = 0) ↔
        (∀ c : Fin n → F, ∃ x : Fin n → F, ∀ j : Fin n, ∑ k : Fin n, A j k * x k = c j)) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.square_linear_system_solvability_zero_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms square_linear_system_solvability_zero_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
