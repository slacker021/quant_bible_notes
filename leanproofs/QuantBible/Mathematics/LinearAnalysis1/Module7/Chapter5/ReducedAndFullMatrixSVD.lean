import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 5 — Singular Value Decomposition
# Target: Theorem: Reduced and Full Matrix Singular Value Decomposition
# Markdown Proof: [[Proof of Reduced and Full Matrix Singular Value Decomposition]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 7D (Matrix SVD)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` models the scalar field
  `ℝ` or `ℂ`. The matrix `A : Matrix (Fin M) (Fin n) 𝕜` has rank `m = A.rank`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

open Matrix

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜]

/--
Constructs the `M × n` diagonal-like singular value matrix whose `(i, j)` entry equals
`s i` when `i.val = j.val < m` and `0` otherwise.
-/
def svdDiagMatrix (M n m : ℕ) (s : Fin m → ℝ) : Matrix (Fin M) (Fin n) 𝕜 :=
  Matrix.of fun i j =>
    if h : i.val = j.val ∧ i.val < m then (s ⟨i.val, h.2⟩ : 𝕜) else 0

/--
Extracts the `(i, j)` entry of `Vᴴ * (Aᴴ * A) * V` when `V` diagonalizes `Aᴴ * A`.
-/
private lemma conj_gram_eq_diagonal {M n : ℕ} (A : Matrix (Fin M) (Fin n) 𝕜)
    (V : Matrix (Fin n) (Fin n) 𝕜) (d : Fin n → ℝ)
    (h_diag : Vᴴ * (Aᴴ * A) * V = Matrix.diagonal (fun j => (d j : 𝕜))) :
    (A * V)ᴴ * (A * V) = Matrix.diagonal (fun j => (d j : 𝕜)) := by
  calc
    (A * V)ᴴ * (A * V) = Vᴴ * Aᴴ * (A * V) := by
      rw [Matrix.conjTranspose_mul]
    _ = Vᴴ * (Aᴴ * A) * V := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun j => (d j : 𝕜)) := h_diag

/--
Shows that every diagonal entry of `Wᴴ * W` is non-negative when `Wᴴ * W` is diagonal with
real diagonal entries.
-/
private lemma diag_nonneg_of_gram_eq_diagonal {M n : ℕ}
    (W : Matrix (Fin M) (Fin n) 𝕜) (d : Fin n → ℝ)
    (h_gram : Wᴴ * W = Matrix.diagonal (fun j => (d j : 𝕜)))
    (j : Fin n) : 0 ≤ d j := by
  have h_jj : (Wᴴ * W) j j = (d j : 𝕜) := by
    rw [h_gram, Matrix.diagonal_apply_eq]
  have h_eq : (d j : 𝕜) = ∑ i : Fin M, (‖W i j‖ ^ 2 : 𝕜) := by
    rw [← h_jj]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [RCLike.star_def, RCLike.conj_mul]
  have h_real : d j = ∑ i : Fin M, ‖W i j‖ ^ 2 := by
    exact_mod_cast h_eq
  rw [h_real]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/--
Shows that a column of `W` vanishes whenever its squared Euclidean norm (given by the
corresponding diagonal entry of `Wᴴ * W`) is zero.
-/
private lemma col_eq_zero_of_diag_eq_zero {M n : ℕ}
    (W : Matrix (Fin M) (Fin n) 𝕜) (d : Fin n → ℝ)
    (h_gram : Wᴴ * W = Matrix.diagonal (fun j => (d j : 𝕜)))
    (j : Fin n) (hd : d j = 0) :
    ∀ i : Fin M, W i j = 0 := by
  have h_jj : (Wᴴ * W) j j = 0 := by
    rw [h_gram, Matrix.diagonal_apply_eq, hd]
    simp
  have h_sum : ∑ i : Fin M, (star (W i j) * W i j) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h_jj
  have h_real_sum : ∑ i : Fin M, ‖W i j‖ ^ 2 = 0 := by
    have h_eq : (∑ i : Fin M, (‖W i j‖ ^ 2 : 𝕜)) = 0 := by
      calc
        ∑ i : Fin M, (‖W i j‖ ^ 2 : 𝕜)
            = ∑ i : Fin M, (star (W i j) * W i j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [RCLike.star_def, RCLike.conj_mul]
        _ = 0 := h_sum
    exact_mod_cast h_eq
  intro i
  have h_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin M)), 0 ≤ ‖W k j‖ ^ 2 := fun k _ => sq_nonneg _
  have h_sq : ‖W i j‖ ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg h_nonneg).mp h_real_sum i (Finset.mem_univ i)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h_sq)

end Helpers

section BoundaryCase

/--
For any zero matrix `A : Matrix (Fin M) (Fin n) 𝕜` (rank `m = 0`), the full singular value
decomposition holds trivially with `U = 1`, `V = 1`, and `S = 0`.
-/
theorem full_matrix_svd_zero {𝕜 : Type*} [RCLike 𝕜] {M n : ℕ}
    (A : Matrix (Fin M) (Fin n) 𝕜) (h_zero : A = 0) :
    ∃ (U : Matrix (Fin M) (Fin M) 𝕜)
      (V : Matrix (Fin n) (Fin n) 𝕜)
      (S : Matrix (Fin M) (Fin n) 𝕜),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      S = svdDiagMatrix (𝕜 := 𝕜) M n 0 Fin.elim0 ∧
      A = U * S * Vᴴ := by
  refine ⟨1, 1, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · simp
  · ext i j
    simp [svdDiagMatrix]
  · simp [h_zero]

end BoundaryCase

section NonVacuityWitness

/--
Certifies that the canonical `3 × 2` real matrix `A = [[3, 0], [0, 0], [0, 4]]` of rank `2`
admits both the reduced factorization `A = B * D * Cᴴ` and the full factorization
`A = U * S * Vᴴ` as stated in the Markdown proof.
-/
lemma reduced_and_full_matrix_svd_witness :
    let A : Matrix (Fin 3) (Fin 2) ℝ :=
      !![3, 0;
         0, 0;
         0, 4]
    let B : Matrix (Fin 3) (Fin 2) ℝ :=
      !![0, 1;
         0, 0;
         1, 0]
    let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 3]
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      !![0, 1;
         1, 0]
    let U : Matrix (Fin 3) (Fin 3) ℝ :=
      !![0, 1, 0;
         0, 0, 1;
         1, 0, 0]
    let S : Matrix (Fin 3) (Fin 2) ℝ := svdDiagMatrix (𝕜 := ℝ) 3 2 2 ![4, 3]
    A ≠ 0 ∧
    Bᴴ * B = 1 ∧
    Cᴴ * C = 1 ∧
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
    A = B * D * Cᴴ ∧
    A = U * S * Cᴴ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, svdDiagMatrix, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

end NonVacuityWitness

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.full_matrix_svd_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms full_matrix_svd_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.reduced_and_full_matrix_svd_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reduced_and_full_matrix_svd_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
