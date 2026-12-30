import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.PolynomialRepresentationAndKernelRangeInvarianceOfPositiveSquareRoot

/-!
# Audit File for:
  Module7.Chapter3.PolynomialRepresentationAndKernelRangeInvarianceOfPositiveSquareRoot
# Markdown Proof: [[Proof of Polynomial Representation and Kernel-Range Invariance
  of the Positive Square Root]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops positivity of `R` (keeping `T` positive and `R * R = T`) and exhibits
-- the nilpotent shift `R(x₁, x₂) = (x₂, 0)` on `ℝ²`, which squares to `T = 0`
-- (positive) yet satisfies `ker R ≠ ker T`.
/--
Demonstrates that removing positivity on `R` admits a non-zero nilpotent operator
`R` on `ℝ²` squaring to the positive operator `T = 0` whose kernel strictly differs
from `ker T`.
-/
lemma polynomial_representation_and_kernel_range_invariance_sensitivity_counterexample :
    ∃ (T R : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T.IsPositive ∧
      R * R = T ∧
      LinearMap.ker R ≠ LinearMap.ker T := by
  let shift : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then x 1 else 0)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  refine ⟨0, shift, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => by simp, fun _ => by simp⟩
  · ext x i
    fin_cases i <;> simp [shift]
  · intro h_ker
    have h_mem_T :
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
          LinearMap.ker (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
      simp
    have h_mem_R : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ LinearMap.ker shift := by
      rw [h_ker]
      exact h_mem_T
    rw [LinearMap.mem_ker] at h_mem_R
    have h0 := congr_arg (fun v => v 0) h_mem_R
    simp [shift] at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T R : V →ₗ[𝕜] V)
    (hT : T.IsPositive)
    (hR : R.IsPositive)
    (h_sq : R * R = T) : True := by
  have _ : And T.IsPositive (And R.IsPositive (R * R = T)) := ⟨hT, hR, h_sq⟩
  fail_if_success (have _ : LinearMap.ker R ≠ LinearMap.ker T := by aesop)
  fail_if_success (have _ : LinearMap.range R ≠ LinearMap.range T := by aesop)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.polynomial_representation_and_kernel_range_invariance_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_representation_and_kernel_range_invariance_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
