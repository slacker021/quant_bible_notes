import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.MatrixRepresentationOfTheAdjointInOrthonormalBases

/-!
# Audit File for: MatrixRepresentationOfTheAdjointInOrthonormalBases
# Markdown Proof: [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks

open LinearMap Matrix
open scoped InnerProductSpace

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the orthonormality requirement on the basis and shows that for a concrete
-- non-orthonormal basis of `ℝ²` (`(1, 0)` and `(1, 1)`), the matrix of the adjoint
-- of a linear map `T` does not equal the conjugate transpose (transpose) of the matrix of `T`.
/--
Demonstrates that removing the orthonormality hypothesis on the basis invalidates
the identity `M(T*) = (M(T))*` for a concrete linear operator on `ℝ²`.
-/
lemma matrix_representation_of_adjoint_sensitivity_counterexample :
    ∃ (b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      toMatrix b b (adjoint T) ≠ (toMatrix b b T).conjTranspose := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; 0, 1]
  have hP_mul : P * Pinv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  have hPinv_mul : Pinv * P = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [P, Pinv, Matrix.mul_apply, Fin.sum_univ_two]
  let b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    e.toBasis.map (LinearEquiv.ofLinearMap
      (toLin e.toBasis e.toBasis P) (toLin e.toBasis e.toBasis Pinv)
      (by rw [← toLin_mul, hP_mul, toLin_one])
      (by rw [← toLin_mul, hPinv_mul, toLin_one]))
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    toLin e.toBasis e.toBasis !![0, 0; 1, 0]
  refine ⟨b, T, ?_⟩
  intro h_eq
  have h_00 := congr_fun (congr_fun h_eq 0) 0
  have h_adj_e : toMatrix e.toBasis e.toBasis (adjoint T) = !![0, 1; 0, 0] := by
    rw [matrix_representation_of_adjoint T e e]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [T, toMatrix_toLin, Matrix.conjTranspose_apply]
  have h_b_to_e : ∀ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      toMatrix b b S = Pinv * toMatrix e.toBasis e.toBasis S * P := by
    intro S
    have h_change : toMatrix b e.toBasis LinearMap.id = P := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [b, toMatrix_apply, toLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, P]
    have h_change_inv : toMatrix e.toBasis b LinearMap.id = Pinv := by
      have h_mul : toMatrix e.toBasis b LinearMap.id * P = 1 := by
        rw [← h_change, ← toMatrix_comp, LinearMap.comp_id, toMatrix_id]
      calc
        toMatrix e.toBasis b LinearMap.id
            = toMatrix e.toBasis b LinearMap.id * (P * Pinv) := by rw [hP_mul, Matrix.mul_one]
        _ = (toMatrix e.toBasis b LinearMap.id * P) * Pinv := (Matrix.mul_assoc _ _ _).symm
        _ = Pinv := by rw [h_mul, Matrix.one_mul]
    calc
      toMatrix b b S
          = toMatrix e.toBasis b LinearMap.id * toMatrix e.toBasis e.toBasis S *
              toMatrix b e.toBasis LinearMap.id := by
            rw [← toMatrix_comp, LinearMap.id_comp, ← toMatrix_comp, LinearMap.comp_id]
      _ = Pinv * toMatrix e.toBasis e.toBasis S * P := by rw [h_change_inv, h_change]
  rw [h_b_to_e (adjoint T), h_b_to_e T, h_adj_e] at h_00
  norm_num [T, P, Pinv, toMatrix_toLin, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fin.sum_univ_two] at h_00

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (T : V →ₗ[𝕜] W)
    (e : OrthonormalBasis ι 𝕜 V)
    (f : OrthonormalBasis κ 𝕜 W) : True := by
  have _ := (T, e, f)
  fail_if_success
    (have _ : toMatrix f.toBasis e.toBasis (adjoint T) ≠
        (toMatrix e.toBasis f.toBasis T).conjTranspose := by aesop)
  fail_if_success
    (have _ : toMatrix f.toBasis e.toBasis (adjoint T) ≠
        (toMatrix e.toBasis f.toBasis T).conjTranspose := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks.matrix_representation_of_adjoint_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_representation_of_adjoint_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.Checks
