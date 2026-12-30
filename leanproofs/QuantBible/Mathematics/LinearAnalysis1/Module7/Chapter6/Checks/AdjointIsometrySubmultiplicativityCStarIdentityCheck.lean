import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.AdjointIsometrySubmultiplicativityCStarIdentity

/-!
# Audit File: AdjointIsometrySubmultiplicativityCStarIdentity
# Markdown Proof: [[Proof of Adjoint Isometry, Submultiplicativity, and the C-Star Identity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

open ContinuousLinearMap

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the normality premise from `normal_pow_opNorm`
admits a concrete operator `T` on `ℝ²` (the nilpotent shift `T(x, y) = (y, 0)`)
with `0 < 2` for which `‖T ^ 2‖ ≠ ‖T‖ ^ 2`.
-/
lemma normal_pow_opNorm_sensitivity_counterexample :
    ∃ (T : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2))) (k : ℕ),
      0 < k ∧
      T.adjoint.comp T ≠ T.comp T.adjoint ∧
      ‖T ^ k‖ ≠ ‖T‖ ^ k := by
  let shiftLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then v 1 else 0)
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    shiftLin.toContinuousLinearMap
  have hT_sq : T ^ 2 = 0 := by
    ext v i
    fin_cases i <;> simp [T, shiftLin, sq, mul_def]
  have hT_ne : T ≠ 0 := by
    intro h
    have h1 := congr_arg (fun f => f (EuclideanSpace.single 1 1)) h
    have h2 := congr_arg (fun v => v 0) h1
    simp [T, shiftLin] at h2
  have h_norm_ne : ‖T ^ 2‖ ≠ ‖T‖ ^ 2 := by
    rw [hT_sq, norm_zero]
    intro h
    have h0 : ‖T‖ = 0 := by nlinarith [norm_nonneg T]
    exact hT_ne (norm_eq_zero.mp h0)
  have h_not_normal : T.adjoint.comp T ≠ T.comp T.adjoint := by
    intro h_norm
    exact h_norm_ne (normal_pow_opNorm T h_norm 2 (by omega))
  exact ⟨T, 2, by omega, h_not_normal, h_norm_ne⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (T : V →L[𝕜] V)
    (h_normal : T.adjoint.comp T = T.comp T.adjoint)
    (k : ℕ)
    (h_pos : 0 < k) : True := by
  have _ := And.intro h_normal h_pos
  fail_if_success
    (have _ : ‖T ^ k‖ ≠ ‖T‖ ^ k := by aesop)
  fail_if_success
    (have _ : ‖T ^ k‖ ≠ ‖T‖ ^ k := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.normal_pow_opNorm_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_pow_opNorm_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
