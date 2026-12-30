-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 4 — Isometries, Unitary Operators, and Matrix Factorization
# Target: Theorem: Cholesky Factorization
# Markdown Proof: [[Proof of Cholesky Factorization.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 7.C / Matrix Factorizations (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ is represented by `[RCLike 𝕜]`.
  The positive definite matrix $B \in \mathbb{F}^{n,n}$ is represented by `hB : B.PosDef` on
  `Matrix (Fin n) (Fin n) 𝕜`. Additional Lean-only technical typeclasses: `[RCLike 𝕜]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

open Matrix
open scoped ComplexOrder

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a matrix which is both upper triangular and lower triangular is diagonal.
-/
private lemma eq_diagonal_of_isUpper_isLower
    {𝕜 : Type*} [Zero 𝕜] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) 𝕜)
    (h_upper : M.IsUpperTriangular)
    (h_lower : M.IsLowerTriangular) :
    M = diagonal (fun i => M i i) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp
  · simp only [diagonal_apply_ne _ h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact h_lower hlt
    · exact h_upper hgt

/--
Shows that an upper-triangular matrix over `RCLike 𝕜` with strictly positive real diagonal
entries has nonzero determinant and is therefore invertible.
-/
private lemma isUnit_of_isUpperTriangular_pos_diag
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (R : Matrix (Fin n) (Fin n) 𝕜)
    (h_upper : R.IsUpperTriangular)
    (h_pos : ∀ i, 0 < RCLike.re (R i i)) :
    IsUnit R := by
  rw [isUnit_iff_isUnit_det]
  rw [det_of_isUpperTriangular h_upper]
  rw [isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i _ hzero
  have hre : RCLike.re (R i i) = 0 := by simp [hzero]
  linarith [h_pos i]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the existence and uniqueness of the Cholesky factorization: for every positive
definite matrix $B \in \mathbb{F}^{n,n}$ over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$,
there exists a unique upper-triangular matrix $R \in \mathbb{F}^{n,n}$ with strictly positive
real diagonal entries such that $B = R^* R$.
-/
theorem cholesky_factorization
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) 𝕜)
    (hB : B.PosDef) :
    ∃! R : Matrix (Fin n) (Fin n) 𝕜,
      R.IsUpperTriangular ∧
      (∀ i, 0 < RCLike.re (R i i) ∧ RCLike.im (R i i) = 0) ∧
      B = Rᴴ * R := by
  -- Milestone 1: Extract the LDL decomposition B = L D Lᴴ.
  let L : Matrix (Fin n) (Fin n) 𝕜 := LDL.lower hB
  let d_raw : Fin n → 𝕜 := LDL.diagEntries hB
  have hL_lower : L.IsLowerTriangular := LDL.isLowerTriangular_lower hB
  have hLDL : L * diagonal d_raw * Lᴴ = B := LDL.lower_conj_diag hB
  -- Milestone 2: Verify that every diagonal entry of D is strictly positive and real.
  have hd_pos : ∀ i, 0 < RCLike.re (d_raw i) ∧ RCLike.im (d_raw i) = 0 := by
    intro i
    have h_inv_unit : IsUnit (LDL.lowerInv hB) := isUnit_of_invertible (LDL.lowerInv hB)
    have h_row_ne : star (LDL.lowerInv hB i) ≠ 0 := by
      intro hzero
      have hrow : ∀ j, LDL.lowerInv hB i j = 0 := by
        intro j
        have := congrFun (congrArg star hzero) j
        simpa using this
      have hdet_zero : (LDL.lowerInv hB).det = 0 := det_eq_zero_of_row_eq_zero i hrow
      have hdet_unit : IsUnit (LDL.lowerInv hB).det :=
        (isUnit_iff_isUnit_det (LDL.lowerInv hB)).mp h_inv_unit
      exact hdet_unit.ne_zero hdet_zero
    have hpos_val : (0 : 𝕜) < d_raw i := by
      have h := hB.dotProduct_mulVec_pos h_row_ne
      simpa [d_raw, LDL.diagEntries, EuclideanSpace.inner_toLp_toLp, dotProduct_comm] using h
    rw [RCLike.pos_iff] at hpos_val
    exact hpos_val
  -- Milestone 3: Verify that the diagonal entries of L equal 1.
  have hLinv_diag : ∀ i, LDL.lowerInv hB i i = 1 := by
    intro i
    let := (Bᵀ.toNormedAddCommGroup hB.transpose)
    let := (Bᵀ.toInnerProductSpace hB.transpose.posSemidef)
    have h_gs : (LDL.lowerInv hB) i =
        InnerProductSpace.gramSchmidt 𝕜 (Pi.basisFun 𝕜 (Fin n)) i := rfl
    rw [h_gs, InnerProductSpace.gramSchmidt_def]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.basisFun_apply, Pi.single_eq_same]
    rw [sub_eq_self]
    refine Finset.sum_eq_zero ?_
    intro c hc
    have hci : c < i := Finset.mem_Iio.mp hc
    simp_rw [Submodule.starProjection_singleton]
    have hzero : (LDL.lowerInv hB) c i = 0 := LDL.isLowerTriangular_lowerInv hB hci
    change InnerProductSpace.gramSchmidt 𝕜 (Pi.basisFun 𝕜 (Fin n)) c i = 0 at hzero
    simp [Pi.smul_apply, hzero]
  have hL_diag : ∀ i, L i i = 1 := by
    intro i
    have hmul : (LDL.lowerInv hB * L) i i = 1 := by
      change (LDL.lowerInv hB * (LDL.lowerInv hB)⁻¹) i i = 1
      rw [Matrix.mul_inv_of_invertible]
      simp
    rw [Matrix.mul_apply] at hmul
    have hsum : ∑ j : Fin n, LDL.lowerInv hB i j * L j i = LDL.lowerInv hB i i * L i i := by
      refine Finset.sum_eq_single i ?_ (by simp)
      intro j _ hji
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · have hzero : L j i = 0 := hL_lower hlt
        simp [hzero]
      · have hzero : LDL.lowerInv hB i j = 0 := LDL.isLowerTriangular_lowerInv hB hgt
        simp [hzero]
    rw [hsum, hLinv_diag i, one_mul] at hmul
    exact hmul
  -- Milestone 4: Define R = D^{1/2} Lᴴ and verify all three Cholesky properties.
  let d_sqrt : Fin n → ℝ := fun i => Real.sqrt (RCLike.re (d_raw i))
  let Dhalf : Matrix (Fin n) (Fin n) 𝕜 := diagonal (fun i => (d_sqrt i : 𝕜))
  let R : Matrix (Fin n) (Fin n) 𝕜 := Dhalf * Lᴴ
  have hR_upper : R.IsUpperTriangular := by
    have h1 : Dhalf.IsUpperTriangular := by
      intro i j hij
      exact diagonal_apply_ne _ (ne_of_gt hij)
    have h2 : Lᴴ.IsUpperTriangular := by
      intro i j hij
      simp only [conjTranspose_apply]
      rw [hL_lower hij, star_zero]
    exact h1.mul h2
  have hR_diag : ∀ i, 0 < RCLike.re (R i i) ∧ RCLike.im (R i i) = 0 := by
    intro i
    have h_eq : R i i = (d_sqrt i : 𝕜) := by
      simp [R, Dhalf, Matrix.mul_apply, diagonal_apply, hL_diag i]
    rw [h_eq]
    constructor
    · rw [RCLike.ofReal_re]
      exact Real.sqrt_pos.mpr (hd_pos i).1
    · exact RCLike.ofReal_im (d_sqrt i)
  have hR_fact : B = Rᴴ * R := by
    have hDhalf_conj : Dhalfᴴ = Dhalf := by
      ext i j
      by_cases h : i = j
      · subst h
        simp [Dhalf]
      · simp [Dhalf, h, Ne.symm h]
    have hDhalf_sq : Dhalf * Dhalf = diagonal d_raw := by
      ext i j
      by_cases h : i = j
      · subst h
        simp only [Dhalf, diagonal_mul_diagonal, diagonal_apply_eq]
        have hre_nonneg : 0 ≤ RCLike.re (d_raw i) := le_of_lt (hd_pos i).1
        have hsq : (d_sqrt i : 𝕜) * (d_sqrt i : 𝕜) = (RCLike.re (d_raw i) : 𝕜) := by
          rw [← RCLike.ofReal_mul]
          congr 1
          exact Real.mul_self_sqrt hre_nonneg
        rw [hsq]
        have him : RCLike.im (d_raw i) = 0 := (hd_pos i).2
        rw [← RCLike.re_add_im (d_raw i), him]
        simp
      · simp [Dhalf, h]
    calc
      B = L * diagonal d_raw * Lᴴ := hLDL.symm
      _ = L * (Dhalf * Dhalf) * Lᴴ := by rw [hDhalf_sq]
      _ = (L * Dhalf) * (Dhalf * Lᴴ) := by simp only [Matrix.mul_assoc]
      _ = (Dhalf * Lᴴ)ᴴ * (Dhalf * Lᴴ) := by
          rw [conjTranspose_mul, conjTranspose_conjTranspose, hDhalf_conj]
      _ = Rᴴ * R := rfl
  -- Milestone 5: Prove uniqueness of R.
  refine ⟨R, ⟨hR_upper, hR_diag, hR_fact⟩, ?_⟩
  rintro S ⟨hS_upper, hS_diag, hS_fact⟩
  have hR_unit : IsUnit R := isUnit_of_isUpperTriangular_pos_diag R hR_upper (fun i => (hR_diag i).1)
  have hS_unit : IsUnit S := isUnit_of_isUpperTriangular_pos_diag S hS_upper (fun i => (hS_diag i).1)
  let : Invertible R := hR_unit.invertible
  let : Invertible S := hS_unit.invertible
  let M : Matrix (Fin n) (Fin n) 𝕜 := S * R⁻¹
  have h_eq : Sᴴ * S = Rᴴ * R := by rw [← hS_fact, hR_fact]
  -- Show M is unitary: Mᴴ * M = 1.
  have hM_unitary : Mᴴ * M = 1 := by
    have h_conj_eq : (R⁻¹)ᴴ * Sᴴ = (S * R⁻¹)⁻¹ := by
      have h1 : Sᴴ * S * R⁻¹ = Rᴴ := by
        rw [h_eq, Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      have h2 : (R⁻¹)ᴴ * (Sᴴ * S * R⁻¹) = 1 := by
        rw [h1, ← conjTranspose_mul, Matrix.mul_inv_of_invertible, conjTranspose_one]
      exact (Matrix.inv_eq_left_inv (by simpa [M, Matrix.mul_assoc] using h2)).symm
    calc
      Mᴴ * M = (R⁻¹)ᴴ * Sᴴ * (S * R⁻¹) := by simp [M, conjTranspose_mul, Matrix.mul_assoc]
      _ = (S * R⁻¹)⁻¹ * (S * R⁻¹) := by rw [h_conj_eq]
      _ = 1 := by
          have : Invertible (S * R⁻¹) := invertibleMul S R⁻¹
          exact Matrix.inv_mul_of_invertible _
  -- M is upper triangular (product of upper triangular matrices).
  have hRinv_upper : R⁻¹.IsUpperTriangular := by
    exact blockTriangular_inv_of_blockTriangular hR_upper
  have hM_upper : M.IsUpperTriangular := hS_upper.mul hRinv_upper
  -- Mᴴ = M⁻¹ is lower triangular, and M⁻¹ is upper triangular, so Mᴴ is upper triangular;
  -- hence M is both upper and lower triangular, so M is diagonal.
  have hM_diag : M = diagonal (fun i => M i i) := by
    have hMinv_eq : Mᴴ = M⁻¹ := (Matrix.inv_eq_left_inv hM_unitary).symm
    have hMinv_upper : M⁻¹.IsUpperTriangular := by
      let : Invertible M := invertibleMul S R⁻¹
      exact blockTriangular_inv_of_blockTriangular hM_upper
    have hM_lower : M.IsLowerTriangular := by
      intro i j hij
      have hzero : Mᴴ j i = 0 := by
        rw [hMinv_eq]
        exact hMinv_upper hij
      simpa [conjTranspose_apply] using congrArg star hzero
    exact eq_diagonal_of_isUpper_isLower M hM_upper hM_lower
  -- Each diagonal entry of M is a positive real number with squared norm 1, so it equals 1.
  have hM_eq_one : M = 1 := by
    rw [hM_diag]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [diagonal_apply_eq, one_apply_eq]
      have hRinv_diag_val : R⁻¹ i i = (R i i)⁻¹ := by
        have hmul : (R * R⁻¹) i i = 1 := by
          rw [Matrix.mul_inv_of_invertible]
          simp
        rw [Matrix.mul_apply] at hmul
        have hsum : ∑ j : Fin n, R i j * R⁻¹ j i = R i i * R⁻¹ i i := by
          refine Finset.sum_eq_single i ?_ (by simp)
          intro j _ hji
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · simp [hR_upper hlt]
          · simp [hRinv_upper hgt]
        rw [hsum] at hmul
        exact eq_inv_of_mul_eq_one_right hmul
      have hM_diag_val : M i i = S i i * (R i i)⁻¹ := by
        have hsum : M i i = S i i * R⁻¹ i i := by
          change (S * R⁻¹) i i = S i i * R⁻¹ i i
          rw [Matrix.mul_apply]
          refine Finset.sum_eq_single i ?_ (by simp)
          intro j _ hji
          rcases lt_or_gt_of_ne hji with hlt | hgt
          · simp [hS_upper hlt]
          · simp [hRinv_upper hgt]
        rw [hsum, hRinv_diag_val]
      have hM_pos : 0 < RCLike.re (M i i) ∧ RCLike.im (M i i) = 0 := by
        rw [hM_diag_val]
        have hS_real : S i i = (RCLike.re (S i i) : 𝕜) := by
          rw [← RCLike.re_add_im (S i i), (hS_diag i).2]
          simp
        have hR_real : R i i = (RCLike.re (R i i) : 𝕜) := by
          rw [← RCLike.re_add_im (R i i), (hR_diag i).2]
          simp
        rw [hS_real, hR_real, ← RCLike.ofReal_inv, ← RCLike.ofReal_mul]
        constructor
        · rw [RCLike.ofReal_re]
          exact mul_pos (hS_diag i).1 (inv_pos.mpr (hR_diag i).1)
        · exact RCLike.ofReal_im _
      have hM_sq : star (M i i) * M i i = 1 := by
        have h := congrFun (congrFun hM_unitary i) i
        rw [hM_diag] at h
        simpa [Matrix.mul_apply, diagonal_apply] using h
      have hM_real : M i i = (RCLike.re (M i i) : 𝕜) := by
        rw [← RCLike.re_add_im (M i i), hM_pos.2]
        simp
      rw [hM_real] at hM_sq ⊢
      have hre_sq : RCLike.re (M i i) * RCLike.re (M i i) = 1 := by
        rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul] at hM_sq
        exact_mod_cast hM_sq
      have hre_eq_one : RCLike.re (M i i) = 1 := by
        nlinarith [hM_pos.1]
      simp [hre_eq_one]
    · simp [h]
  -- Conclude S = R from S * R⁻¹ = 1.
  calc
    S = S * (R⁻¹ * R) := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one]
    _ = M * R := by simp [M, Matrix.mul_assoc]
    _ = 1 * R := by rw [hM_eq_one]
    _ = R := Matrix.one_mul R

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `cholesky_factorization` are jointly satisfiable by the
concrete $2 \times 2$ real positive definite matrix $B = \begin{pmatrix} 1 & 2 \\ 2 & 5 \end{pmatrix}$
with Cholesky factor $R = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}$.
-/
lemma cholesky_factorization_witness :
    ∃ (B : Matrix (Fin 2) (Fin 2) ℝ),
      B.PosDef ∧
      ∃ (R : Matrix (Fin 2) (Fin 2) ℝ),
        R.IsUpperTriangular ∧
        (∀ i, 0 < RCLike.re (R i i) ∧ RCLike.im (R i i) = 0) ∧
        B = Rᴴ * R ∧
        R ≠ 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![2, 5]]
  let R : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 2], ![0, 1]]
  have hB_herm : B.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [B, Matrix.conjTranspose, Matrix.transpose]
  have hB_pos : ∀ x : Fin 2 → ℝ, x ≠ 0 → 0 < dotProduct (star x) (B *ᵥ x) := by
    intro x hx
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hx
      ext i
      fin_cases i <;> [exact h.1; exact h.2]
    have hquad : dotProduct (star x) (B *ᵥ x) = (x 0 + 2 * x 1) ^ 2 + (x 1) ^ 2 := by
      simp [B, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    rw [hquad]
    rcases hx_ne with h0 | h1
    · by_cases h1' : x 1 = 0
      · simp [h1']
        exact sq_pos_of_ne_zero h0
      · positivity
    · positivity
  have hR_upper : R.IsUpperTriangular := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [R]
  have hR_diag : ∀ i : Fin 2, 0 < RCLike.re (R i i) ∧ RCLike.im (R i i) = 0 := by
    intro i
    fin_cases i <;> norm_num [R]
  have hfact : B = Rᴴ * R := by
    ext i j
    change B i j = ∑ k : Fin 2, star (R k i) * R k j
    fin_cases i <;> fin_cases j <;> norm_num [B, R, Fin.sum_univ_two]
  have hne : R ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 1
    norm_num [R] at this
  exact ⟨B, Matrix.PosDef.of_dotProduct_mulVec_pos hB_herm hB_pos, R, hR_upper, hR_diag, hfact, hne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.cholesky_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cholesky_factorization

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.cholesky_factorization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cholesky_factorization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
