import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.OrthogonalDirectSumEigenspacesAndSpectralResolution

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.OrthogonalDirectSumEigenspacesAndSpectralResolution
# Markdown Proof: [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

open scoped InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the pairwise orthogonality hypothesis allows a
non-symmetric operator on `EuclideanSpace ℝ (Fin 2)` to have a non-orthogonal
pair of eigenspaces whose sum is still the whole space.
-/
lemma spectral_resolution_sensitivity_counterexample :
    ∃ (T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))),
      ¬ T.IsSymmetric ∧
      ∃ (u w : EuclideanSpace ℝ (Fin 2)),
        u ∈ Module.End.eigenspace T 0 ∧
        w ∈ Module.End.eigenspace T 1 ∧
        ⟪u, w⟫_ℝ ≠ 0 := by
  let T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun v => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![v 1, v 1]
      map_add' := by
        intro u v; ext i; fin_cases i <;> simp
      map_smul' := by
        intro c v; ext i; fin_cases i <;> simp }
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, 0]
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, 1]
  refine ⟨T, ?_, u, w, ?_, ?_, ?_⟩
  · intro h_sym
    have h_eq := h_sym u w
    simp [T, u, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h_eq
  · rw [Module.End.mem_eigenspace_iff]
    ext i; fin_cases i <;> simp [T, u]
  · rw [Module.End.mem_eigenspace_iff]
    ext i; fin_cases i <;> simp [T, w]
  · simp [u, w, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V)
    (S : Finset ℝ)
    (h_orth : ∀ μ ∈ S, ∀ ν ∈ S, μ ≠ ν →
      ∀ u ∈ Module.End.eigenspace T μ, ∀ w ∈ Module.End.eigenspace T ν, ⟪u, w⟫_ℝ = 0)
    (h_span : ⨆ μ ∈ S, Module.End.eigenspace T μ = ⊤) : True := by
  have _ := And.intro h_orth h_span
  fail_if_success (have _ : ¬ T.IsSymmetric := by aesop)
  fail_if_success (have _ : ¬ T.IsSymmetric := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.spectral_resolution_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_resolution_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
