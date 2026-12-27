import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.InconsistencyOverdeterminedSystems

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.InconsistencyOverdeterminedSystems
# Markdown Proof: [[Proof of Inconsistency of Overdetermined Inhomogeneous Linear Systems]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

open scoped BigOperators

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the overdetermined premise `n < m` (taking `m = 1`, `n = 1`, `A₀₀ = 1` over `ℝ`).
-- Every right-hand side `c : Fin 1 → ℝ` admits the solution `x = c`, so no inconsistent `c` exists.
/--
Demonstrates that removing the overdetermined hypothesis `n < m` admits a square
system (`m = 1`, `n = 1`, `A₀₀ = 1`) over `ℝ` that is consistent for every right-hand side.
-/
lemma inconsistency_overdetermined_systems_sensitivity_counterexample :
    ∃ (m n : ℕ) (A : Fin m → Fin n → ℝ),
      0 < m ∧
      0 < n ∧
      ¬ ∃ c : Fin m → ℝ,
        c ≠ 0 ∧
        ¬ ∃ x : Fin n → ℝ, ∀ j : Fin m, ∑ k : Fin n, A j k * x k = c j := by
  let A : Fin 1 → Fin 1 → ℝ := fun _ _ => 1
  refine ⟨1, 1, A, by norm_num, by norm_num, ?_⟩
  rintro ⟨c, _, h_no_sol⟩
  apply h_no_sol
  refine ⟨c, ?_⟩
  intro j
  simp only [A, one_mul, Finset.univ_unique, Finset.sum_singleton]
  have h_eq : (default : Fin 1) = j := Subsingleton.elim _ _
  rw [h_eq]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    (m n : ℕ)
    (h_m_pos : 0 < m)
    (h_n_pos : 0 < n)
    (h_overdet : n < m)
    (A : Fin m → Fin n → F) : True := by
  have _ := h_m_pos
  have _ := h_n_pos
  have _ := h_overdet
  have _ := A
  fail_if_success
    (have _ : ¬ ∃ c : Fin m → F,
        c ≠ 0 ∧ ¬ ∃ x : Fin n → F, ∀ j : Fin m, ∑ k : Fin n, A j k * x k = c j := by aesop)
  fail_if_success
    (have _ : ¬ ∃ c : Fin m → F,
        c ≠ 0 ∧ ¬ ∃ x : Fin n → F, ∀ j : Fin m, ∑ k : Fin n, A j k * x k = c j := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.inconsistency_overdetermined_systems_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inconsistency_overdetermined_systems_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
