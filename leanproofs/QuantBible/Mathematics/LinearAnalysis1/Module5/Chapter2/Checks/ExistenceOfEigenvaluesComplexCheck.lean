import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceOfEigenvaluesComplex

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceOfEigenvaluesComplex
# Markdown Proof: [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the nonzero-dimension premise (`1 ≤ finrank ℂ V`) and exhibits the
-- zero-dimensional complex vector space `PUnit`, where no nonzero eigenvector exists.
/--
Demonstrates that removing the hypothesis `1 ≤ Module.finrank ℂ V` admits a
finite-dimensional complex vector space with a linear operator that has no
eigenvalue with a nonzero eigenvector.
-/
lemma exists_eigenvalue_complex_sensitivity_counterexample :
    ∃ (T : PUnit →ₗ[ℂ] PUnit),
      Module.finrank ℂ PUnit = 0 ∧
      ¬ (∃ (μ : ℂ) (w : PUnit), w ≠ 0 ∧ T w = μ • w) := by
  refine ⟨0, ?_, ?_⟩
  · exact Module.finrank_zero_of_subsingleton
  · rintro ⟨_, w, hw, _⟩
    exact hw (Subsingleton.elim w 0)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (h_dim : 1 ≤ Module.finrank ℂ V)
    (T : V →ₗ[ℂ] V) : True := by
  have _ := h_dim
  have _ := T
  fail_if_success
    (have _ : ¬ (∃ (μ : ℂ) (w : V), w ≠ 0 ∧ T w = μ • w) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ (μ : ℂ) (w : V), w ≠ 0 ∧ T w = μ • w) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.Checks.exists_eigenvalue_complex_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_eigenvalue_complex_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module5.Chapter2.Checks
