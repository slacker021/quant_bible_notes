import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.SelfAdjointAlgebraicClosure

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.SelfAdjointAlgebraicClosure
# Markdown Proof: [[Proof of Algebraic Closure, Commutativity of Products, and Inversion of Self-Adjoint Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that non-commuting self-adjoint operators on `ℝ²` fail to have a
-- self-adjoint product.
/--
Exhibits two self-adjoint operators on `ℝ²` (a diagonal reflection and a coordinate swap)
that do not commute and whose product is not self-adjoint.
-/
lemma self_adjoint_mul_sensitivity_counterexample :
    ∃ (S T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      LinearMap.adjoint S = S ∧
      LinearMap.adjoint T = T ∧
      LinearMap.adjoint (S * T) ≠ S * T := by
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, -x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 1, x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  have hS : LinearMap.adjoint S = S := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right]
    simp [S, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hT : LinearMap.adjoint T = T := by
    apply LinearMap.ext
    intro y
    apply ext_inner_left ℝ
    intro x
    rw [LinearMap.adjoint_inner_right]
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  refine ⟨S, T, hS, hT, ?_⟩
  intro h_mul
  have h_comm : T * S = S * T := (self_adjoint_mul_iff_commute S T hS hT).mp h_mul
  have h_eval := congr_arg (fun f => f (WithLp.toLp 2 ![1, 0]) 1) h_comm
  simp [S, T] at h_eval
  norm_num at h_eval

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (S T : V →ₗ[𝕜] V)
    (h_sa_S : LinearMap.adjoint S = S)
    (h_sa_T : LinearMap.adjoint T = T) : True := by
  have _ := And.intro h_sa_S h_sa_T
  fail_if_success
    (have _ : ¬ (LinearMap.adjoint (S * T) = S * T ↔ T * S = S * T) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.adjoint (S * T) = S * T ↔ T * S = S * T) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.self_adjoint_mul_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_mul_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
