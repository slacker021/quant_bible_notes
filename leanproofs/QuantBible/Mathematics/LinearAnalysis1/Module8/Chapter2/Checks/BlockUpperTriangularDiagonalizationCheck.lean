import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.BlockUpperTriangularDiagonalization

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.BlockUpperTriangularDiagonalization
# Markdown Proof: [[Proof of Block Upper-Triangular Diagonalization via Generalized Eigenspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `[Nontrivial V]` premise and exhibits the zero space `V = Fin 0 → ℂ`,
-- where the unique operator has zero eigenvalues (`m = 0`), violating `0 < m`.
/--
Demonstrates that removing the nonzero-space hypothesis `[Nontrivial V]` admits the
zero-dimensional complex vector space `Fin 0 → ℂ`, on which no operator possesses
any eigenvalue and therefore `0 < m` fails.
-/
lemma block_upper_triangular_diagonalization_sensitivity_counterexample :
    ∃ (T : Module.End ℂ (Fin 0 → ℂ)),
      Module.finrank ℂ (Fin 0 → ℂ) = 0 ∧
      ¬ ∃ (m : ℕ) (lam : Fin m → ℂ),
        0 < m ∧ (∀ j : Fin m, T.HasEigenvalue (lam j)) := by
  refine ⟨0, by simp, ?_⟩
  rintro ⟨m, lam, hm_pos, h_eig⟩
  have h0 : (0 : Module.End ℂ (Fin 0 → ℂ)).HasEigenvalue (lam ⟨0, hm_pos⟩) :=
    h_eig ⟨0, hm_pos⟩
  rw [Module.End.hasEigenvalue_iff] at h0
  apply h0
  rw [Submodule.eq_bot_iff]
  intro v _
  exact Subsingleton.elim v 0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (T : Module.End ℂ V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ ∃ (m : ℕ), 0 < m := by aesop)
  fail_if_success
    (have _ : ¬ ∃ (m : ℕ), 0 < m := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks.block_upper_triangular_diagonalization_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms block_upper_triangular_diagonalization_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.Checks
