/-
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.SpectralCharacterizationsComplexNormalSubclasses
# Markdown Proof: [[Proof of Spectral Characterizations of Complex Normal Operator Subclasses]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.SpectralCharacterizationsComplexNormalSubclasses

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the normality hypothesis `h_norm` and exhibits the non-normal nilpotent
-- operator `T(z₁, z₂) = (z₂, 0)` on `ℂ²`: its only eigenvalue is `0 ∈ ℝ`, yet `T* ≠ T`.
/--
Demonstrates that removing the normality hypothesis admits a concrete operator on `ℂ²`
whose only eigenvalue is `0` (hence real, contained in `{0, 1}`, and purely imaginary),
yet which is neither self-adjoint nor a scalar multiple of the identity.
-/
lemma spectral_characterizations_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      (∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ = 0) ∧
      LinearMap.adjoint T ≠ T := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then z 1 else 0)
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  refine ⟨T, ?_, ?_⟩
  · intro μ hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have h0 : v 1 = μ * v 0 := by
      have := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0) hv_eq
      simpa [T] using this
    have h1 : 0 = μ * v 1 := by
      have := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 1) hv_eq
      simpa [T] using this
    by_contra hμ_ne
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hμ_ne
    have hv0 : v 0 = 0 := by
      rw [hv1] at h0
      exact (mul_eq_zero.mp h0.symm).resolve_left hμ_ne
    apply hv_ne
    ext i
    fin_cases i
    · exact hv0
    · exact hv1
  · intro h_sa
    have h_inner : inner ℂ (T (WithLp.toLp 2 ![0, 1])) (WithLp.toLp 2 ![1, 0]) =
        inner ℂ (WithLp.toLp 2 ![0, 1]) (T (WithLp.toLp 2 ![1, 0])) := by
      calc
        inner ℂ (T (WithLp.toLp 2 ![0, 1])) (WithLp.toLp 2 ![1, 0])
            = inner ℂ (WithLp.toLp 2 ![0, 1]) (LinearMap.adjoint T (WithLp.toLp 2 ![1, 0])) := by
              rw [LinearMap.adjoint_inner_right]
        _ = inner ℂ (WithLp.toLp 2 ![0, 1]) (T (WithLp.toLp 2 ![1, 0])) := by rw [h_sa]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T] at h_inner

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) : True := by
  have _ := h_norm
  fail_if_success
    (have _ : ¬ (LinearMap.adjoint T = T ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ.im = 0) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.adjoint T = T ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ.im = 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.spectral_characterizations_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_characterizations_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
