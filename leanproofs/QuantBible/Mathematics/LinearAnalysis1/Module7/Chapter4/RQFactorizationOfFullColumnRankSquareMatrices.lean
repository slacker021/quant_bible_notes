import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.RCLike.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 4: Isometries, Unitary Operators, and Matrix Factorization
# Target: Theorem: RQ Factorization of Full-Column-Rank Square Matrices
# Markdown Proof: [[Proof of RQ Factorization of Full-Column-Rank Square Matrices]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7 (QR/RQ Factorization)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` represents `ℝ` or `ℂ` uniformly.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

open Matrix BigOperators

section Helpers

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/--
States that a square matrix is upper triangular.
-/
private def IsUpperTri (M : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ i j : Fin n, j < i → M i j = 0

/--
States that a square matrix is lower triangular.
-/
private def IsLowerTri (M : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ i j : Fin n, i < j → M i j = 0

/--
States that a square matrix has strictly positive real diagonal entries.
-/
private def HasPosRealDiag (M : Matrix (Fin n) (Fin n) 𝕜) : Prop :=
  ∀ i : Fin n, 0 < RCLike.re (M i i) ∧ RCLike.im (M i i) = 0

/--
Shows that a matrix with strictly positive real diagonal entries has nonzero diagonal entries.
-/
private lemma diag_ne_zero_of_hasPosRealDiag {M : Matrix (Fin n) (Fin n) 𝕜}
    (h_pos : HasPosRealDiag M) (i : Fin n) : M i i ≠ 0 := by
  intro h_zero
  have h_re : 0 < RCLike.re (M i i) := (h_pos i).1
  rw [h_zero, map_zero] at h_re
  exact lt_irrefl 0 h_re

/--
Shows that a matrix with strictly positive real diagonal entries equals the real cast of its
real part along the diagonal.
-/
private lemma diag_eq_ofReal_re {M : Matrix (Fin n) (Fin n) 𝕜}
    (h_pos : HasPosRealDiag M) (i : Fin n) :
    M i i = (RCLike.re (M i i) : 𝕜) := by
  have h_im : RCLike.im (M i i) = 0 := (h_pos i).2
  apply RCLike.ext
  · simp
  · simp [h_im]

/--
Shows that the conjugate transpose of an upper-triangular matrix is lower triangular.
-/
private lemma isLowerTri_conjTranspose {M : Matrix (Fin n) (Fin n) 𝕜}
    (h_up : IsUpperTri M) : IsLowerTri Mᴴ := by
  intro i j hij
  simp only [conjTranspose_apply, star_eq_zero]
  exact h_up j i hij

/--
Shows that the conjugate transpose of a lower-triangular matrix is upper triangular.
-/
private lemma isUpperTri_conjTranspose {M : Matrix (Fin n) (Fin n) 𝕜}
    (h_low : IsLowerTri M) : IsUpperTri Mᴴ := by
  intro i j hji
  simp only [conjTranspose_apply, star_eq_zero]
  exact h_low j i hji

/--
Shows that taking the conjugate transpose preserves strictly positive real diagonal entries.
-/
private lemma hasPosRealDiag_conjTranspose {M : Matrix (Fin n) (Fin n) 𝕜}
    (h_pos : HasPosRealDiag M) : HasPosRealDiag Mᴴ := by
  intro i
  simp only [conjTranspose_apply, RCLike.star_def, RCLike.conj_re, RCLike.conj_im,
    neg_eq_zero]
  exact h_pos i

/--
Shows that the conjugate transpose of a unitary matrix is unitary.
-/
private lemma conjTranspose_mem_unitaryGroup {Q : Matrix (Fin n) (Fin n) 𝕜}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    Qᴴ ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hQ' : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
  simpa [star_eq_conjTranspose, conjTranspose_conjTranspose] using hQ'

/--
Shows that the product of two upper-triangular matrices is upper triangular.
-/
private lemma isUpperTri_mul {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUpperTri A) (hB : IsUpperTri B) : IsUpperTri (A * B) := by
  intro i j hji
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro k _
  by_cases h : k < i
  · rw [hA i k h, zero_mul]
  · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp h)
    rw [hB k j hjk, mul_zero]

/--
Shows that an upper-triangular matrix with strictly positive real diagonal entries has
strictly positive real diagonal entries preserved under multiplication.
-/
private lemma hasPosRealDiag_mul_upper {A B : Matrix (Fin n) (Fin n) 𝕜}
    (hA : IsUpperTri A) (hB : IsUpperTri B)
    (hAp : HasPosRealDiag A) (hBp : HasPosRealDiag B) :
    HasPosRealDiag (A * B) := by
  intro i
  have h_diag : (A * B) i i = A i i * B i i := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hA i k hlt, zero_mul]
      · rw [hB k i hgt, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  rw [h_diag, diag_eq_ofReal_re hAp i, diag_eq_ofReal_re hBp i]
  have h_mul : (RCLike.re (A i i) : 𝕜) * (RCLike.re (B i i) : 𝕜) =
      ((RCLike.re (A i i) * RCLike.re (B i i) : ℝ) : 𝕜) := by
    push_cast; rfl
  rw [h_mul]
  exact ⟨by simpa using mul_pos (hAp i).1 (hBp i).1, by simp⟩

/--
Shows that a unitary, upper-triangular matrix with strictly positive real diagonal entries
must be the identity matrix.
-/
private lemma eq_one_of_unitary_upper_posDiag {U : Matrix (Fin n) (Fin n) 𝕜}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) 𝕜)
    (h_up : IsUpperTri U)
    (h_pos : HasPosRealDiag U) : U = 1 := by
  have hU_right : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hU_left : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have h_row : ∀ i : Fin n, ∑ j : Fin n, ‖U i j‖ ^ 2 = 1 := by
    intro i
    have h_entry : (U * Uᴴ) i i = 1 := by rw [hU_right]; simp
    rw [Matrix.mul_apply] at h_entry
    simp only [conjTranspose_apply, RCLike.star_def] at h_entry
    have h_re := congrArg RCLike.re h_entry
    simp only [map_sum, RCLike.one_re] at h_re
    rw [← h_re]
    apply Finset.sum_congr rfl
    intro j _
    rw [RCLike.mul_conj]
    simp
  have h_main_nat : ∀ m : ℕ, (hm : m < n) → ∀ j : Fin n,
      U ⟨m, hm⟩ j = if (⟨m, hm⟩ : Fin n) = j then 1 else 0 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let i : Fin n := ⟨m, hm⟩
      have h_col_entry : (Uᴴ * U) i i = 1 := by rw [hU_left]; simp
      rw [Matrix.mul_apply] at h_col_entry
      simp only [conjTranspose_apply, RCLike.star_def] at h_col_entry
      have h_col_re := congrArg RCLike.re h_col_entry
      simp only [map_sum, RCLike.one_re] at h_col_re
      have h_sum_eq : ∑ k : Fin n, RCLike.re (starRingEnd 𝕜 (U k i) * U k i) =
          ‖U i i‖ ^ 2 := by
        rw [Finset.sum_eq_single i]
        · rw [RCLike.conj_mul]
          simp
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · have h_zero : U k i = 0 := by
              have h_eq := ih k.val hlt k.isLt i
              simpa [Fin.ext_iff, ne_of_lt hlt] using h_eq
            simp [h_zero]
          · simp [h_up k i hgt]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [h_sum_eq] at h_col_re
      have h_diag_one : U i i = 1 := by
        rw [diag_eq_ofReal_re h_pos i] at h_col_re ⊢
        have h_norm : ‖(RCLike.re (U i i) : 𝕜)‖ = RCLike.re (U i i) := by
          rw [RCLike.norm_ofReal, abs_of_pos (h_pos i).1]
        rw [h_norm] at h_col_re
        have h_re_one : RCLike.re (U i i) = 1 := by
          nlinarith [(h_pos i).1]
        simp [h_re_one]
      intro j
      by_cases hij : i = j
      · rw [ite_eq_left hij]
        exact hij ▸ h_diag_one
      · rw [ite_eq_right hij]
        have h_row_i := h_row i
        have h_sum_rest : ∑ k ∈ Finset.univ.erase i, ‖U i k‖ ^ 2 = 0 := by
          have h_split := Finset.add_sum_erase Finset.univ (fun k => ‖U i k‖ ^ 2)
            (Finset.mem_univ i)
          rw [h_diag_one, norm_one, one_pow] at h_split
          linarith
        have h_term_zero : ‖U i j‖ ^ 2 = 0 := by
          have hj_mem : j ∈ Finset.univ.erase i :=
            Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
          exact le_antisymm
            (le_trans (Finset.single_le_sum (f := fun k => ‖U i k‖ ^ 2)
              (fun _ _ => sq_nonneg _) hj_mem)
              (le_of_eq h_sum_rest))
            (sq_nonneg _)
        have h_norm_zero : ‖U i j‖ = 0 := by nlinarith
        exact norm_eq_zero.mp h_norm_zero
  ext i j
  rw [h_main_nat i.val i.isLt j]
  simp [Matrix.one_apply]

/--
Shows that a matrix with linearly independent columns is invertible.
-/
private lemma isUnit_det_of_linearIndependent_cols {A : Matrix (Fin n) (Fin n) 𝕜}
    (h_indep : LinearIndependent 𝕜 (fun j i => A i j)) : IsUnit A.det := by
  have h_inj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h_lin : ∑ j : Fin n, v j • (fun i => A i j) = 0 := by
      ext i
      have hi := congrFun hv i
      simpa [mulVecLin_apply, mulVec, dotProduct, mul_comm] using hi
    have h_zero := (Fintype.linearIndependent_iff.mp h_indep) v h_lin
    ext j
    exact h_zero j
  have h_det_ne : A.det ≠ 0 := by
    intro h_det
    obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h_det
    exact hv_ne (h_inj (by simpa [mulVecLin_apply] using hv_eq))
  exact isUnit_iff_ne_zero.mpr h_det_ne

/--
Shows that if a square matrix has linearly independent columns, then its conjugate transpose
also has linearly independent columns.
-/
private lemma linearIndependent_cols_conjTranspose {A : Matrix (Fin n) (Fin n) 𝕜}
    (h_indep : LinearIndependent 𝕜 (fun j i => A i j)) :
    LinearIndependent 𝕜 (fun j i => Aᴴ i j) := by
  have h_det_A : IsUnit A.det := isUnit_det_of_linearIndependent_cols h_indep
  have h_det_Ah : IsUnit Aᴴ.det := by
    rw [det_conjTranspose]
    exact h_det_A.star
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have h_mul : Aᴴ.mulVec v = 0 := by
    ext i
    have hi := congrFun hv i
    simpa [mulVec, dotProduct, mul_comm] using hi
  have h_v : v = 0 := by
    calc v = (Aᴴ⁻¹ * Aᴴ).mulVec v := by
          rw [Matrix.nonsing_inv_mul _ h_det_Ah, one_mulVec]
      _ = Aᴴ⁻¹.mulVec (Aᴴ.mulVec v) := by rw [mulVec_mulVec]
      _ = Aᴴ⁻¹.mulVec 0 := by rw [h_mul]
      _ = 0 := mulVec_zero _
  intro j
  exact congrFun h_v j

/--
Establishes existence of the QR factorization for a square matrix with linearly independent
columns via Gram-Schmidt orthonormalization.
-/
private lemma qr_exists {B : Matrix (Fin n) (Fin n) 𝕜}
    (h_indep : LinearIndependent 𝕜 (fun j i => B i j)) :
    ∃ (Q R : Matrix (Fin n) (Fin n) 𝕜),
      B = Q * R ∧
      Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧
      IsUpperTri R ∧
      HasPosRealDiag R := by
  let f : Fin n → EuclideanSpace 𝕜 (Fin n) := fun j => WithLp.toLp 2 (fun i => B i j)
  have h_f : LinearIndependent 𝕜 f :=
    h_indep.map' (WithLp.linearEquiv 2 𝕜 (Fin n → 𝕜)).symm.toLinearMap
      (LinearEquiv.ker _)
  let e : Fin n → EuclideanSpace 𝕜 (Fin n) := InnerProductSpace.gramSchmidtNormed 𝕜 f
  have h_on : Orthonormal 𝕜 e := InnerProductSpace.gramSchmidtNormed_orthonormal h_f
  let Q : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => e j i
  have h_QtQ : Qᴴ * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, Q, of_apply]
    have h_inner : @inner 𝕜 (EuclideanSpace 𝕜 (Fin n)) _ (e i) (e j) =
        ∑ k : Fin n, star (e i k) * e j k := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    rw [← h_inner]
    exact orthonormal_iff_ite.mp h_on i j
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff]
    simpa [star_eq_conjTranspose] using mul_eq_one_comm.mp h_QtQ
  let R : Matrix (Fin n) (Fin n) 𝕜 := Qᴴ * B
  have h_BR : B = Q * R := by
    calc B = (1 : Matrix (Fin n) (Fin n) 𝕜) * B := by simp
      _ = (Q * Qᴴ) * B := by
          rw [show Q * Qᴴ = 1 by
            simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ_unit]
      _ = Q * (Qᴴ * B) := by rw [Matrix.mul_assoc]
  have h_R_entry : ∀ i j : Fin n,
      R i j = @inner 𝕜 (EuclideanSpace 𝕜 (Fin n)) _ (e i) (f j) := by
    intro i j
    change (Qᴴ * B) i j = _
    rw [Matrix.mul_apply]
    simp only [conjTranspose_apply, Q, of_apply, f, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm]
    rfl
  have h_R_up : IsUpperTri R := by
    intro i j hji
    rw [h_R_entry i j]
    have h_gs_orth : @inner 𝕜 (EuclideanSpace 𝕜 (Fin n)) _ (InnerProductSpace.gramSchmidt 𝕜 f i) (f j) = 0 :=
      InnerProductSpace.gramSchmidt_inv_triangular 𝕜 f hji
    simp only [e, InnerProductSpace.gramSchmidtNormed, inner_smul_left, h_gs_orth, mul_zero]
  have h_R_pos : HasPosRealDiag R := by
    intro i
    rw [h_R_entry i i]
    have h_gs_ne : InnerProductSpace.gramSchmidt 𝕜 f i ≠ 0 :=
      InnerProductSpace.gramSchmidt_ne_zero i h_f
    have h_norm_pos : 0 < ‖InnerProductSpace.gramSchmidt 𝕜 f i‖ :=
      norm_pos_iff.mpr h_gs_ne
    have h_inner_eq : @inner 𝕜 (EuclideanSpace 𝕜 (Fin n)) _ (e i) (f i) =
        (‖InnerProductSpace.gramSchmidt 𝕜 f i‖ : 𝕜) := by
      have h_def := InnerProductSpace.gramSchmidt_def'' 𝕜 f i
      have h_sum_zero :
          ∑ k ∈ Finset.Iio i,
            @inner 𝕜 (EuclideanSpace 𝕜 (Fin n)) _ (e i)
              ((@inner 𝕜 (EuclideanSpace 𝕜 (Fin n)) _ (InnerProductSpace.gramSchmidt 𝕜 f k) (f i) /
                (‖InnerProductSpace.gramSchmidt 𝕜 f k‖ : 𝕜) ^ 2) •
                InnerProductSpace.gramSchmidt 𝕜 f k) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have hki : k ≠ i := ne_of_lt (Finset.mem_Iio.mp hk)
        have h_orth : @inner 𝕜 (EuclideanSpace 𝕜 (Fin n)) _
            (InnerProductSpace.gramSchmidt 𝕜 f i) (InnerProductSpace.gramSchmidt 𝕜 f k) = 0 :=
          InnerProductSpace.gramSchmidt_orthogonal 𝕜 f hki.symm
        simp only [e, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right,
          h_orth, mul_zero]
      rw [h_def, inner_add_right, inner_sum, h_sum_zero, add_zero]
      simp only [e, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_self_eq_norm_sq_to_K,
        map_inv₀, RCLike.conj_ofReal]
      have h_ne : (‖InnerProductSpace.gramSchmidt 𝕜 f i‖ : 𝕜) ≠ 0 := by
        exact_mod_cast (ne_of_gt h_norm_pos)
      field_simp [h_ne]
    rw [h_inner_eq]
    exact ⟨by simpa using h_norm_pos, by simp⟩
  exact ⟨Q, R, h_BR, hQ_unit, h_R_up, h_R_pos⟩

/--
Establishes uniqueness of the QR factorization for a square matrix with linearly independent
columns.
-/
private lemma qr_unique {Q₁ R₁ Q₂ R₂ : Matrix (Fin n) (Fin n) 𝕜}
    (h_eq : Q₁ * R₁ = Q₂ * R₂)
    (hQ₁ : Q₁ ∈ Matrix.unitaryGroup (Fin n) 𝕜)
    (hQ₂ : Q₂ ∈ Matrix.unitaryGroup (Fin n) 𝕜)
    (hR₁_up : IsUpperTri R₁) (hR₁_pos : HasPosRealDiag R₁)
    (hR₂_up : IsUpperTri R₂) (hR₂_pos : HasPosRealDiag R₂) :
    Q₁ = Q₂ ∧ R₁ = R₂ := by
  have h_det_R₁ : IsUnit R₁.det := by
    rw [det_of_isUpperTri R₁ hR₁_up]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ =>
      diag_ne_zero_of_hasPosRealDiag hR₁_pos i)
  have h_U_unit : Q₂ᴴ * Q₁ ∈ Matrix.unitaryGroup (Fin n) 𝕜 :=
    Submonoid.mul_mem _ (conjTranspose_mem_unitaryGroup hQ₂) hQ₁
  have h_UR : (Q₂ᴴ * Q₁) * R₁ = R₂ := by
    calc (Q₂ᴴ * Q₁) * R₁ = Q₂ᴴ * (Q₁ * R₁) := Matrix.mul_assoc _ _ _
      _ = Q₂ᴴ * (Q₂ * R₂) := by rw [h_eq]
      _ = (Q₂ᴴ * Q₂) * R₂ := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * R₂ := by
          rw [show Q₂ᴴ * Q₂ = 1 by
            simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hQ₂]
      _ = R₂ := Matrix.one_mul _
  have h_U_eq : Q₂ᴴ * Q₁ = R₂ * R₁⁻¹ := by
    calc Q₂ᴴ * Q₁ = (Q₂ᴴ * Q₁) * (R₁ * R₁⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ h_det_R₁, Matrix.mul_one]
      _ = ((Q₂ᴴ * Q₁) * R₁) * R₁⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = R₂ * R₁⁻¹ := by rw [h_UR]
  have h_R₁_inv_up : IsUpperTri R₁⁻¹ := isUpperTri_inv_of_isUpperTri hR₁_up h_det_R₁
  have h_R₁_inv_pos : HasPosRealDiag R₁⁻¹ := by
    intro i
    have h_mul : (R₁ * R₁⁻¹) i i = 1 := by
      rw [Matrix.mul_nonsing_inv R₁ h_det_R₁, one_apply_eq]
    rw [Matrix.mul_apply] at h_mul
    rw [Finset.sum_eq_single i] at h_mul
    · rw [diag_eq_ofReal_re hR₁_pos i] at h_mul
      have h_inv_eq : R₁⁻¹ i i = ((RCLike.re (R₁ i i))⁻¹ : 𝕜) := by
        have := eq_inv_of_mul_eq_one_right h_mul
        simpa using this
      rw [h_inv_eq]
      refine ⟨?_, by simp⟩
      have h_pos_re : 0 < (RCLike.re (R₁ i i))⁻¹ := inv_pos.mpr (hR₁_pos i).1
      rw [← RCLike.ofReal_inv, RCLike.ofReal_re]
      exact h_pos_re
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hR₁_up i k hlt, zero_mul]
      · rw [h_R₁_inv_up k i hgt, mul_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have h_U_up : IsUpperTri (Q₂ᴴ * Q₁) := by
    rw [h_U_eq]; exact isUpperTri_mul hR₂_up h_R₁_inv_up
  have h_U_pos : HasPosRealDiag (Q₂ᴴ * Q₁) := by
    rw [h_U_eq]; exact hasPosRealDiag_mul_upper hR₂_up h_R₁_inv_up hR₂_pos h_R₁_inv_pos
  have h_U_one : Q₂ᴴ * Q₁ = 1 := eq_one_of_unitary_upper_posDiag h_U_unit h_U_up h_U_pos
  have h_Q_eq : Q₁ = Q₂ := by
    calc Q₁ = 1 * Q₁ := (Matrix.one_mul _).symm
      _ = (Q₂ * Q₂ᴴ) * Q₁ := by
          rw [show Q₂ * Q₂ᴴ = 1 by
            simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hQ₂]
      _ = Q₂ * (Q₂ᴴ * Q₁) := Matrix.mul_assoc _ _ _
      _ = Q₂ * 1 := by rw [h_U_one]
      _ = Q₂ := Matrix.mul_one _
  have h_R_eq : R₁ = R₂ := by
    rw [h_U_one, Matrix.one_mul] at h_UR
    exact h_UR
  exact ⟨h_Q_eq, h_R_eq⟩
where
  det_of_isUpperTri (M : Matrix (Fin n) (Fin n) 𝕜) (hM : IsUpperTri M) :
      M.det = ∏ i : Fin n, M i i := by
    exact Matrix.det_of_isUpperTriangular (fun i j hij => hM i j hij)
  isUpperTri_inv_of_isUpperTri {M : Matrix (Fin n) (Fin n) 𝕜}
      (hM : IsUpperTri M) (h_det : IsUnit M.det) : IsUpperTri M⁻¹ := by
    intro i j hji
    have h_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M h_det
    have h_ind : ∀ m : ℕ, (hm : m < n) → j < (⟨n - 1 - m, by omega⟩ : Fin n) →
        M⁻¹ ⟨n - 1 - m, by omega⟩ j = 0 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ih =>
        intro hm hjk
        let k : Fin n := ⟨n - 1 - m, by omega⟩
        have h_entry : (M * M⁻¹) k j = 0 := by
          rw [h_mul, one_apply_ne (ne_of_gt hjk)]
        rw [Matrix.mul_apply] at h_entry
        rw [Finset.sum_eq_single k] at h_entry
        · have h_diag_ne : M k k ≠ 0 := by
            intro h_zero
            have h_prod_zero : ∏ t : Fin n, M t t = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k) h_zero
            rw [← det_of_isUpperTri M hM] at h_prod_zero
            exact h_det.ne_zero h_prod_zero
          exact (mul_eq_zero.mp h_entry).resolve_left h_diag_ne
        · intro t _ htk
          rcases lt_or_gt_of_ne htk with hlt | hgt
          · rw [hM k t hlt, zero_mul]
          · have h_t_gt : j < t := lt_trans hjk hgt
            have h_m_lt : n - 1 - t.val < m := by
              have : k.val < t.val := hgt
              have : t.val < n := t.isLt
              dsimp [k] at *
              omega
            have h_eq := ih (n - 1 - t.val) h_m_lt (by omega)
            have h_fin : (⟨n - 1 - (n - 1 - t.val), by omega⟩ : Fin n) = t := by
              ext; dsimp; omega
            rw [h_fin] at h_eq
            rw [h_eq h_t_gt, mul_zero]
        · intro h; exact absurd (Finset.mem_univ k) h
    have h_eq := h_ind (n - 1 - i.val) (by omega)
    have h_fin : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by
      ext; dsimp; omega
    rw [h_fin] at h_eq
    exact h_eq hji

end Helpers

-- Zone 5: Primary Target Theorem
/--
Establishes existence and uniqueness of the RQ factorization for every square matrix over
`ℝ` or `ℂ` with linearly independent columns: there exist a unique lower-triangular matrix `R`
with strictly positive real diagonal entries and a unique unitary matrix `Q` such that `A = R * Q`.
-/
theorem rq_factorization_of_full_column_rank_square_matrices
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (h_indep : LinearIndependent 𝕜 (fun j i => A i j)) :
    ∃! p : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
      A = p.1 * p.2 ∧
      (∀ i j : Fin n, i < j → p.1 i j = 0) ∧
      (∀ i : Fin n, 0 < RCLike.re (p.1 i i) ∧ RCLike.im (p.1 i i) = 0) ∧
      p.2 ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  -- Milestone 1: Linear independence of the columns of `Aᴴ`.
  have h_indep_Ah : LinearIndependent 𝕜 (fun j i => Aᴴ i j) :=
    linearIndependent_cols_conjTranspose h_indep
  -- Milestone 2: Apply QR factorization to `Aᴴ`.
  obtain ⟨Q_t, R_t, h_QR, hQ_t_unit, hR_t_up, hR_t_pos⟩ := qr_exists h_indep_Ah
  let R : Matrix (Fin n) (Fin n) 𝕜 := R_tᴴ
  let Q : Matrix (Fin n) (Fin n) 𝕜 := Q_tᴴ
  -- Milestone 3: Conjugate-transpose `Aᴴ = Q_t * R_t` to obtain `A = R * Q`.
  have h_ARQ : A = R * Q := by
    calc A = (Aᴴ)ᴴ := (conjTranspose_conjTranspose A).symm
      _ = (Q_t * R_t)ᴴ := by rw [h_QR]
      _ = R_tᴴ * Q_tᴴ := conjTranspose_mul Q_t R_t
  have hR_low : IsLowerTri R := isLowerTri_conjTranspose hR_t_up
  have hR_pos : HasPosRealDiag R := hasPosRealDiag_conjTranspose hR_t_pos
  have hQ_unit : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 := conjTranspose_mem_unitaryGroup hQ_t_unit
  -- Milestone 4: Package existence and verify uniqueness via QR uniqueness on `Aᴴ`.
  refine ⟨(R, Q), ⟨h_ARQ, hR_low, hR_pos, hQ_unit⟩, ?_⟩
  rintro ⟨R', Q'⟩ ⟨h_AR'Q', hR'_low, hR'_pos, hQ'_unit⟩
  have h_QR' : Q'ᴴ * R'ᴴ = Q_t * R_t := by
    calc Q'ᴴ * R'ᴴ = (R' * Q')ᴴ := (conjTranspose_mul R' Q').symm
      _ = Aᴴ := by rw [← h_AR'Q']
      _ = Q_t * R_t := h_QR
  have ⟨h_Q_eq, h_R_eq⟩ := qr_unique h_QR'
    (conjTranspose_mem_unitaryGroup hQ'_unit) hQ_t_unit
    (isUpperTri_conjTranspose hR'_low) (hasPosRealDiag_conjTranspose hR'_pos)
    hR_t_up hR_t_pos
  have hR_eq_final : R' = R := by
    calc R' = (R'ᴴ)ᴴ := (conjTranspose_conjTranspose R').symm
      _ = R_tᴴ := by rw [h_R_eq]
  have hQ_eq_final : Q' = Q := by
    calc Q' = (Q'ᴴ)ᴴ := (conjTranspose_conjTranspose Q').symm
      _ = Q_tᴴ := by rw [h_Q_eq]
  exact Prod.ext hR_eq_final hQ_eq_final

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `rq_factorization_of_full_column_rank_square_matrices` are jointly
satisfiable by the non-diagonal `2 × 2` real matrix `[[1, 1], [0, 1]]`.
-/
lemma rq_factorization_of_full_column_rank_square_matrices_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ),
      LinearIndependent ℝ (fun j i => A i j) ∧
      A ≠ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 1], ![0, 1]]
  refine ⟨A, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro v hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      A, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    intro i
    fin_cases i
    · change v 0 = 0; linarith
    · change v 1 = 0; linarith
  · intro h_eq
    have h01 := congrFun (congrFun h_eq 0) 1
    simp [A] at h01

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.rq_factorization_of_full_column_rank_square_matrices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rq_factorization_of_full_column_rank_square_matrices

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.rq_factorization_of_full_column_rank_square_matrices_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rq_factorization_of_full_column_rank_square_matrices_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
