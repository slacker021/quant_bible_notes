import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.NullSpaceRangeShiftEigenvectorNormalOperators

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.NullSpaceRangeShiftEigenvectorNormalOperators
# Markdown Proof: [[Proof of Null Space, Range, Shift, and Eigenvector Properties of Normal Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

open scoped InnerProductSpace
open LinearMap

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops normality (`T * adjoint T = adjoint T * T`) and exhibits the nilpotent
-- operator `T(x₁, x₂) = (x₂, 0)` on `ℝ²`, for which `ker T ≠ ker T†`.
/--
Demonstrates that removing the normality hypothesis admits a linear operator
on `ℝ²` whose null space does not equal the null space of its adjoint.
-/
lemma normal_ker_eq_adjoint_ker_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T * adjoint T ≠ adjoint T * T ∧
      ker T ≠ ker (adjoint T) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 1, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![0, x 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  have h_adj : S = adjoint T := by
    apply (LinearMap.eq_adjoint_iff S T).mpr
    intro x y
    simp only [PiLp.inner_apply, Fin.sum_univ_two, T, S, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      RCLike.inner_apply, conj_trivial]
    ring
  refine ⟨T, ?_, ?_⟩
  · intro h_norm
    rw [← h_adj] at h_norm
    have h_val := congrArg (fun f => (f (WithLp.toLp 2 ![1, 0])) 0) h_norm
    simp [Module.End.mul_apply, T, S] at h_val
  · intro h_ker
    have h_mem : WithLp.toLp 2 ![1, 0] ∈ ker T := by
      rw [mem_ker]
      ext i
      fin_cases i <;> simp [T]
    rw [h_ker, ← h_adj, mem_ker] at h_mem
    have h_val := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h_mem
    simp [S] at h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_normal : T * adjoint T = adjoint T * T) : True := by
  have _ := h_normal
  fail_if_success
    (have _ : ker T ≠ ker (adjoint T) := by aesop)
  fail_if_success
    (have _ : ker T ≠ ker (adjoint T) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.normal_ker_eq_adjoint_ker_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_ker_eq_adjoint_ker_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
