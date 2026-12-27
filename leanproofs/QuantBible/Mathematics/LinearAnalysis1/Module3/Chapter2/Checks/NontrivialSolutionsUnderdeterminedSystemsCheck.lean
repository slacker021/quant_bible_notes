import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NontrivialSolutionsUnderdeterminedSystems

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NontrivialSolutionsUnderdeterminedSystems
# Markdown Proof: [[Proof of Nontrivial Solutions to Underdetermined Homogeneous Linear Systems]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

open scoped BigOperators

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the underdetermined premise `m < n` (taking `m = 1`, `n = 1`, `A₀₀ = 1` over `ℝ`).
-- The only solution to `1 * x₀ = 0` is `x = 0`, so no nonzero solution exists.
/--
Demonstrates that removing the underdetermined hypothesis `m < n` admits a square
homogeneous system (`m = 1`, `n = 1`, `A₀₀ = 1`) over `ℝ` with only the trivial solution.
-/
lemma nontrivial_solutions_underdetermined_systems_sensitivity_counterexample :
    ∃ (m n : ℕ) (A : Fin m → Fin n → ℝ),
      0 < m ∧
      0 < n ∧
      ¬ ∃ x : Fin n → ℝ,
        x ≠ 0 ∧
        ∀ j : Fin m, ∑ k : Fin n, A j k * x k = 0 := by
  let A : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  refine ⟨1, 1, A, by norm_num, by norm_num, ?_⟩
  rintro ⟨x, hx_ne, h_sol⟩
  apply hx_ne
  funext k
  have h0 := h_sol ⟨0, by norm_num⟩
  simp only [A, one_mul, Finset.univ_unique, Finset.sum_singleton] at h0
  have hk : k = (default : Fin 1) := Subsingleton.elim _ _
  rw [hk]
  exact h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    (m n : ℕ)
    (h_m_pos : 0 < m)
    (h_n_pos : 0 < n)
    (h_underdet : m < n)
    (A : Fin m → Fin n → F) : True := by
  have _ := h_m_pos
  have _ := h_n_pos
  have _ := h_underdet
  have _ := A
  fail_if_success
    (have _ : ¬ ∃ x : Fin n → F,
        x ≠ 0 ∧ ∀ j : Fin m, ∑ k : Fin n, A j k * x k = 0 := by aesop)
  fail_if_success
    (have _ : ¬ ∃ x : Fin n → F,
        x ≠ 0 ∧ ∀ j : Fin m, ∑ k : Fin n, A j k * x k = 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.nontrivial_solutions_underdetermined_systems_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nontrivial_solutions_underdetermined_systems_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
