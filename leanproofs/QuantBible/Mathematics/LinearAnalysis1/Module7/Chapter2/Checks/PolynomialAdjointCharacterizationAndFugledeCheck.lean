/-
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.PolynomialAdjointCharacterizationAndFuglede
# Markdown Proof: [[Proof of Polynomial Adjoint Characterization and Fuglede's Theorem]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.PolynomialAdjointCharacterizationAndFuglede

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops normality (`h_norm`) from `fuglede_theorem` and exhibits a non-normal
-- nilpotent operator `T(z₁, z₂) = (z₂, 0)` with `S = T` on `EuclideanSpace ℂ (Fin 2)`
-- satisfying `S ∘ₗ T = T ∘ₗ S` while violating `S ∘ₗ T* = T* ∘ₗ S`.
/--
Demonstrates that removing the normality hypothesis from `fuglede_theorem` admits
a pair of commuting linear operators `S, T` on `EuclideanSpace ℂ (Fin 2)` such that
`S` fails to commute with `T*`.
-/
lemma fuglede_sensitivity_counterexample :
    ∃ (T S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      S ∘ₗ T = T ∘ₗ S ∧
      ¬ (S ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ S) := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z =>
        WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then z 1 else 0)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  let Tadj : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z =>
        WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 0 else z 0)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  have h_adj : LinearMap.adjoint T = Tadj := by
    refine LinearMap.ext fun x => ?_
    refine ext_inner_right ℂ fun y => ?_
    rw [LinearMap.adjoint_inner_left]
    simp only [T, Tadj, LinearMap.coe_mk, AddHom.coe_mk,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp
  refine ⟨T, T, rfl, ?_⟩
  intro h_fail
  rw [h_adj] at h_fail
  have h_eval := congrArg
    (fun f : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) =>
      f (WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0)) 0) h_fail
  simp [T, Tadj] at h_eval

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T S : V →ₗ[ℂ] V)
    (h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T)
    (h_comm : S ∘ₗ T = T ∘ₗ S) : True := by
  have _ : (LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) ∧ (S ∘ₗ T = T ∘ₗ S) :=
    ⟨h_norm, h_comm⟩
  fail_if_success
    (have _ : ¬ (S ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ S) := by aesop)
  fail_if_success
    (have _ : ¬ (S ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ S) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.fuglede_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fuglede_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
