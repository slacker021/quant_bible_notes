import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.MinimalPolynomialAndEigenvalueConjugationOfTheAdjoint

/-!
# Audit File for: MinimalPolynomialAndEigenvalueConjugationOfTheAdjoint
# Markdown Proof: [[Proof of Minimal Polynomial and Eigenvalue Conjugation of the Adjoint]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that replacing complex conjugation with the identity fails for a non-real
-- eigenvalue `I` of `I • id` on `ℂ²`: `I` is an eigenvalue of `T`, whereas `I` is not an
-- eigenvalue of `T* = (-I) • id`.
/--
Demonstrates that complex conjugation in the eigenvalue duality theorem is essential by
exhibiting a complex operator whose eigenvalue `I` is not an eigenvalue of its adjoint.
-/
lemma eigenvalue_conjugation_necessity_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) (lam : ℂ),
      Module.End.HasEigenvalue T lam ∧
      ¬ Module.End.HasEigenvalue (LinearMap.adjoint T) lam := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) := Complex.I • LinearMap.id
  refine ⟨T, Complex.I, ?_, ?_⟩
  · rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
    intro h_bot
    have h_mem : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ∈
        LinearMap.ker (T - Complex.I • (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] _)) := by
      simp [T]
    rw [h_bot] at h_mem
    have h_coord := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h_mem
    simp [PiLp.single_apply] at h_coord
  · rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
    have h_adj : LinearMap.adjoint T = (-Complex.I) • LinearMap.id := by
      simp [T, LinearMap.adjoint.map_smulₛₗ, Complex.conj_I]
    rw [h_adj]
    apply not_not.mpr
    ext v
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Submodule.mem_bot]
    constructor
    · intro hv
      have h2 : (-2 * Complex.I) • v = 0 := by
        simpa [sub_eq_add_neg, add_smul, two_mul, neg_mul] using hv
      have hne : (-2 * Complex.I : ℂ) ≠ 0 := by
        simp [Complex.I_ne_zero]
      exact (smul_eq_zero.mp h2).resolve_left hne
    · intro hv
      simp [hv]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) : True := by
  have _ := T
  fail_if_success
    (have _ : minpoly 𝕜 (LinearMap.adjoint T) ≠ (minpoly 𝕜 T).map (starRingEnd 𝕜) := by aesop)
  fail_if_success
    (have _ : minpoly 𝕜 (LinearMap.adjoint T) ≠ (minpoly 𝕜 T).map (starRingEnd 𝕜) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.eigenvalue_conjugation_necessity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_conjugation_necessity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
