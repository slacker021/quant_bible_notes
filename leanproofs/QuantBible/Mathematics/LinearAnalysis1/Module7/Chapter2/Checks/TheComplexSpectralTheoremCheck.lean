/-
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.TheComplexSpectralTheorem
# Markdown Proof: [[Proof of The Complex Spectral Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.TheComplexSpectralTheorem

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the normality assumption (`T* T = T T*`) and exhibits a concrete operator
-- on `ℂ²` (the nilpotent Jordan block `(z₁, z₂) ↦ (z₂, 0)`) that is not normal and
-- therefore cannot admit an orthonormal basis of eigenvectors.
/--
Demonstrates that removing the normality premise from `complex_spectral_theorem`
admits a concrete linear operator on `ℂ²` (the nilpotent shift `(z₁, z₂) ↦ (z₂, 0)`)
that is not normal and admits no orthonormal basis of eigenvectors.
-/
lemma complex_spectral_theorem_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      LinearMap.adjoint T ∘ₗ T ≠ T ∘ₗ LinearMap.adjoint T ∧
      ¬ ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)))) ℂ
          (EuclideanSpace ℂ (Fin 2)),
        ∀ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))), ∃ μ : ℂ, T (e k) = μ • e k := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then z 1 else 0)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  have h_adj : ∀ z : EuclideanSpace ℂ (Fin 2),
      LinearMap.adjoint T z = WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else z 0) := by
    intro z
    refine ext_inner_right ℂ fun w => ?_
    rw [LinearMap.adjoint_inner_left]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T]
  have h_not_norm : LinearMap.adjoint T ∘ₗ T ≠ T ∘ₗ LinearMap.adjoint T := by
    intro h_eq
    have h1 := congrFun (congrArg DFunLike.coe h_eq) (WithLp.toLp 2 ![1, 0])
    have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0) h1
    simp [LinearMap.comp_apply, h_adj, T] at h2
  have h_not_eig :
      ¬ ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)))) ℂ
          (EuclideanSpace ℂ (Fin 2)),
        ∀ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))), ∃ μ : ℂ, T (e k) = μ • e k := by
    intro h_eig
    have h_spec := complex_spectral_theorem T
    exact h_not_norm (h_spec.1.mpr (h_spec.2.mpr h_eig))
  exact ⟨T, h_not_norm, h_not_eig⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ ((LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) ↔
      ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ j k : Fin (Module.finrank ℂ V), j ≠ k →
          LinearMap.toMatrix e.toBasis e.toBasis T j k = 0) := by aesop)
  fail_if_success
    (have _ : ¬ ((LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) ↔
      ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ j k : Fin (Module.finrank ℂ V), j ≠ k →
          LinearMap.toMatrix e.toBasis e.toBasis T j k = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.complex_spectral_theorem_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_spectral_theorem_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
