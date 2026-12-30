import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.DirectSumOfEigenspacesAndGeometricMultiplicityBound

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.DirectSumOfEigenspacesAndGeometricMultiplicityBound
# Markdown Proof: [[Proof of Direct Sum of Eigenspaces and Geometric Multiplicity Bound]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks

open Module

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the injectivity premise on the eigenvalue list admits repeated
eigenvalues whose eigenspaces intersect nontrivially and violate the ambient dimension bound.
-/
lemma direct_sum_of_eigenspaces_sensitivity_counterexample :
    ∃ (T : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) (lam : Fin 2 → ℝ),
      ¬ Function.Injective lam ∧
      finrank ℝ (Fin 1 → ℝ) < ∑ k : Fin 2, finrank ℝ (T.eigenspace (lam k)) := by
  refine ⟨LinearMap.id, fun _ => (1 : ℝ), ?_, ?_⟩
  · intro h_inj
    have h_eq : (0 : Fin 2) = 1 := h_inj rfl
    norm_num at h_eq
  · have h_eig : (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)).eigenspace 1 = ⊤ := by
      ext v
      simp [End.mem_eigenspace_iff]
    simp [h_eig]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : End F V)
    (m : ℕ)
    (lam : Fin m → F)
    (h_distinct : Function.Injective lam) : True := by
  have _ := T; have _ := lam; have _ := h_distinct
  fail_if_success
    (have _ : ¬ (∑ k : Fin m, finrank F (T.eigenspace (lam k)) ≤ finrank F V) := by aesop)
  fail_if_success
    (have _ : ¬ (∑ k : Fin m, finrank F (T.eigenspace (lam k)) ≤ finrank F V) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks.direct_sum_of_eigenspaces_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_of_eigenspaces_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.Checks
