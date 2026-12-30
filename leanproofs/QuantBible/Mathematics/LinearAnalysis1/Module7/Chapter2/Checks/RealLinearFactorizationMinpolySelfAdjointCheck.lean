import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.RealLinearFactorizationMinpolySelfAdjoint

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.RealLinearFactorizationMinpolySelfAdjoint
# Markdown Proof:
  [[Proof of Real Linear Factorization of the Minimal Polynomial of a Self-Adjoint Operator.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the self-adjointness hypothesis (`T.IsSymmetric`) and exhibits a concrete
-- rotation-like operator `T(x₁, x₂) = (-x₂, x₁)` on `ℝ²` whose minimal polynomial
-- `X² + 1` has no real roots and therefore cannot factor into real linear factors.
/--
Demonstrates that removing the self-adjointness premise admits a concrete linear operator
on `ℝ²` whose minimal polynomial does not factor into real linear factors.
-/
lemma real_linear_factorization_minpoly_self_adjoint_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      ¬ T.IsSymmetric ∧
      ¬ ∃ roots : Multiset ℝ,
          minpoly ℝ T = (roots.map fun r : ℝ => X - C r).prod := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![-(x 1), x 0]
      map_add' := fun x y => by
        ext i; fin_cases i <;> (simp; try ring)
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp }
  refine ⟨T, ?_, ?_⟩
  · intro h_sa
    have h := h_sa (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, EuclideanSpace.single, Fin.isValue] at h
    norm_num at h
  · rintro ⟨roots, h_eq⟩
    have h_sq : T * T = -1 := by
      ext x i
      fin_cases i <;> simp [T, mul_apply_eq_comp]
    have h_aeval : Polynomial.aeval T (X ^ 2 + 1 : ℝ[X]) = 0 := by
      simp [map_add, map_one, sq, h_sq]
    have h_dvd : minpoly ℝ T ∣ (X ^ 2 + 1 : ℝ[X]) := minpoly.dvd ℝ T h_aeval
    have h_nonconst : 0 < (minpoly ℝ T).natDegree := by
      exact minpoly.natDegree_pos (LinearMap.isIntegral T)
    rw [h_eq] at h_nonconst h_dvd
    cases h_roots : roots using Multiset.induction_on with
    | empty =>
      simp [h_roots] at h_nonconst
    | cons r rs =>
      have h_lin_dvd : (X - C r) ∣ (X ^ 2 + 1 : ℝ[X]) := by
        rw [h_roots] at h_dvd
        simp only [Multiset.map_cons, Multiset.prod_cons] at h_dvd
        exact dvd_trans (dvd_mul_right _ _) h_dvd
      have h_eval : (X ^ 2 + 1 : ℝ[X]).eval r = 0 := by
        rcases h_lin_dvd with ⟨q, hq⟩
        rw [hq]
        simp
      simp only [eval_add, eval_pow, eval_X, eval_one] at h_eval
      nlinarith [sq_nonneg r]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_sa : T.IsSymmetric) : True := by
  have _ := T
  have _ := h_sa
  fail_if_success
    (have _ : ¬ ∃ roots : Multiset ℝ,
        minpoly 𝕜 T = (roots.map fun r : ℝ => X - C (r : 𝕜)).prod := by aesop)
  fail_if_success
    (have _ : ¬ ∃ roots : Multiset ℝ,
        minpoly 𝕜 T = (roots.map fun r : ℝ => X - C (r : 𝕜)).prod := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.real_linear_factorization_minpoly_self_adjoint_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_linear_factorization_minpoly_self_adjoint_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
