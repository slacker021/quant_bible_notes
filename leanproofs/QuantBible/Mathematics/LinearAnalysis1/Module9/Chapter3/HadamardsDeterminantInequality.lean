-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Theorem: Hadamard's Determinant Inequality and Equality Characterization
# Markdown Proof:
  [[Proof of Hadamards Determinant Inequality and Equality Characterization]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜 ∈ {ℝ, ℂ}` is represented by `[RCLike 𝕜]`.
  For `A : Matrix (Fin n) (Fin n) 𝕜`, the Euclidean norm of column `k` is
  `colNorm A k := Real.sqrt (∑ j : Fin n, ‖A j k‖ ^ 2)` and the standard Euclidean
  inner product of columns `j` and `k` is
  `colInner A j k := ∑ i : Fin n, A i j * starRingEnd 𝕜 (A i k)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open scoped BigOperators Matrix
open InnerProductSpace

/-- The Euclidean norm of the `k`-th column of `A : Matrix (Fin n) (Fin n) 𝕜`. -/
noncomputable def colNorm {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (k : Fin n) : ℝ :=
  Real.sqrt (∑ j : Fin n, ‖A j k‖ ^ 2)

/-- The standard Euclidean inner product `⟨v_j, v_k⟩ = ∑ i, A i j * conj (A i k)`
of columns `j` and `k` of `A`. -/
def colInner {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (j k : Fin n) : 𝕜 :=
  ∑ i : Fin n, A i j * starRingEnd 𝕜 (A i k)

lemma colNorm_nonneg {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (k : Fin n) :
    0 ≤ colNorm A k :=
  Real.sqrt_nonneg _

lemma colNorm_sq {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (k : Fin n) :
    colNorm A k ^ 2 = ∑ j : Fin n, ‖A j k‖ ^ 2 := by
  unfold colNorm
  rw [Real.sq_sqrt]
  exact Finset.sum_nonneg (fun j _ => sq_nonneg _)

lemma colNorm_eq_zero_iff {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) (k : Fin n) :
    colNorm A k = 0 ↔ ∀ j : Fin n, A j k = 0 := by
  unfold colNorm
  rw [Real.sqrt_eq_zero (Finset.sum_nonneg (fun j _ => sq_nonneg _))]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)]
  constructor
  · intro h j
    have hj := h j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · intro h j _
    simp [h j]

/-- For a matrix `U` with `Uᴴ * U = 1`, `‖U.det‖ = 1`. -/
private lemma norm_det_eq_one_of_conjTranspose_mul_self
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (U : Matrix (Fin n) (Fin n) 𝕜)
    (hU : Uᴴ * U = 1) :
    ‖U.det‖ = 1 := by
  have h1 : (1 : 𝕜) = starRingEnd 𝕜 U.det * U.det := by
    calc
      (1 : 𝕜) = (1 : Matrix (Fin n) (Fin n) 𝕜).det := Matrix.det_one.symm
      _ = (Uᴴ * U).det := by rw [← hU]
      _ = Uᴴ.det * U.det := Matrix.det_mul _ _
      _ = starRingEnd 𝕜 U.det * U.det := by rw [Matrix.det_conjTranspose]; rfl
  have hre := congrArg RCLike.re h1
  simp [RCLike.conj_mul] at hre
  have hnonneg : 0 ≤ ‖U.det‖ := norm_nonneg _
  nlinarith

/-- For a matrix `Q` with `Qᴴ * Q = 1`, multiplying by `Q` preserves column norms. -/
private lemma colNorm_mul_eq_of_conjTranspose_mul_self
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Q R : Matrix (Fin n) (Fin n) 𝕜)
    (hQ : Qᴴ * Q = 1) (k : Fin n) :
    colNorm (Q * R) k = colNorm R k := by
  have hsq : colNorm (Q * R) k ^ 2 = colNorm R k ^ 2 := by
    have hinner : colInner (Q * R) k k = colInner R k k := by
      have hmul : ((Q * R)ᴴ * (Q * R)) k k = (Rᴴ * R) k k := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc Qᴴ Q R, hQ, Matrix.one_mul]
      simpa [colInner, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using hmul
    have hre := congrArg RCLike.re hinner
    simpa [colInner, colNorm_sq, RCLike.mul_conj, RCLike.ofReal_re] using hre
  have h1 := colNorm_nonneg (Q * R) k
  have h2 := colNorm_nonneg R k
  nlinarith

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hag : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hsg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hag hsg hs0 (ha0.trans hag)

private lemma real_prod_lt_prod {ι : Type*} (s : Finset ι)
    (f g : ι → ℝ) (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hlt
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    have ha_le : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
    have hs_pos : 0 < ∏ i ∈ s, f i :=
      Finset.prod_pos (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have hs_le : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      real_prod_le_prod s f g
        (fun i hi => (hf i (Finset.mem_insert_of_mem hi)).le)
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
    rcases hlt with ⟨k, hk, hkl⟩
    rcases Finset.mem_insert.mp hk with hka | hks
    · rw [hka] at hkl
      calc f a * ∏ i ∈ s, f i ≤ f a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_left hs_le ha_pos.le
        _ < g a * ∏ i ∈ s, g i := mul_lt_mul_of_pos_right hkl (hs_pos.trans_le hs_le)
    · have hs_lt : ∏ i ∈ s, f i < ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
           ⟨k, hks, hkl⟩
      calc f a * ∏ i ∈ s, f i < f a * ∏ i ∈ s, g i := mul_lt_mul_of_pos_left hs_lt ha_pos
        _ ≤ g a * ∏ i ∈ s, g i := mul_le_mul_of_nonneg_right ha_le (hs_pos.trans hs_lt).le

/-- Helper: existence of a QR factorization `A = Q * R` with `Qᴴ * Q = 1`,
`R` upper triangular, and `R k k = (r_k : 𝕜)` with `0 < r_k` when `A.det ≠ 0`. -/
private lemma exists_qr_of_det_ne_zero
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (hdet : A.det ≠ 0) :
    ∃ (Q R : Matrix (Fin n) (Fin n) 𝕜),
      Qᴴ * Q = 1 ∧
      R.BlockTriangular id ∧
      (∀ k : Fin n, 0 < RCLike.re (R k k) ∧ R k k = (RCLike.re (R k k) : 𝕜)) ∧
      A = Q * R := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨1, 1, by simp, fun i => Fin.elim0 i, fun k => Fin.elim0 k, by ext i; exact Fin.elim0 i⟩
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let v : Fin n → EuclideanSpace 𝕜 (Fin n) := fun k => WithLp.toLp 2 (fun j => A j k)
  have hli : LinearIndependent 𝕜 v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hmul : A.mulVec c = 0 := by
      ext j
      have hj := congrFun (congrArg WithLp.ofLp hc) j
      simpa [Matrix.mulVec, dotProduct, v, mul_comm] using hj
    have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hdet
    have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hunit
    have hc0 : c = 0 := by
      calc c = (1 : Matrix (Fin n) (Fin n) 𝕜).mulVec c := (Matrix.one_mulVec c).symm
        _ = (A⁻¹ * A).mulVec c := by rw [← hinv]
        _ = A⁻¹.mulVec (A.mulVec c) := (Matrix.mulVec_mulVec c A⁻¹ A).symm
        _ = A⁻¹.mulVec 0 := by rw [hmul]
        _ = 0 := Matrix.mulVec_zero _
    exact congrFun hc0
  let b : Module.Basis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let u : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    gramSchmidtOrthonormalBasis (by simp) b
  let Q : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of (fun i j => (u j).ofLp i)
  let R : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of (fun i j => @inner 𝕜 _ _ (u i) (v j))
  refine ⟨Q, R, ?_, ?_, ?_, ?_⟩
  · -- Qᴴ * Q = 1
    ext i j
    have hij : @inner 𝕜 _ _ (u i) (u j) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst h
        simp [inner_self_eq_norm_sq_to_K, u.orthonormal.1]
      · simp [h, u.orthonormal.2 h]
    simpa [Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using hij
  · -- R is upper triangular
    intro i j hji
    change @inner 𝕜 _ _ (u i) (v j) = 0
    have hmem : v j ∈ Submodule.span 𝕜 (v '' Set.Iic j) :=
      Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
    have hmem' : v j ∈ Submodule.span 𝕜 (b '' Set.Iio i) := by
      refine Submodule.span_mono ?_ hmem
      rintro _ ⟨k, hk, rfl⟩
      exact ⟨k, lt_of_le_of_lt hk hji, by simp [b]⟩
    have horth : u i ∈ (Submodule.span 𝕜 (b '' Set.Iio i))ᗮ := by
      have hu : u i = gramSchmidtNormed 𝕜 b i :=
        gramSchmidtOrthonormalBasis_apply (by simp) (by
          rw [gramSchmidtNormed, smul_ne_zero_iff]
          exact ⟨by simp [norm_ne_zero_iff.mpr (gramSchmidt_ne_zero (𝕜 := 𝕜) i b.linearIndependent)],
                 gramSchmidt_ne_zero (𝕜 := 𝕜) i b.linearIndependent⟩)
      rw [hu, Submodule.mem_orthogonal]
      intro w hw
      have hw' : w ∈ Submodule.span 𝕜 (gramSchmidt 𝕜 b '' Set.Iio i) := by
        rwa [← span_gramSchmidt_Iio] at hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw'
      · rintro _ ⟨k, hk, rfl⟩
        rw [gramSchmidtNormed, inner_smul_right, gramSchmidt_orthogonal 𝕜 b hk.ne, mul_zero]
      · simp
      · intro x y _ _ hx hy; rw [inner_add_left, hx, hy, add_zero]
      · intro c x _ hx; rw [inner_smul_left, hx, mul_zero]
    exact inner_eq_zero_symm.mp (horth (v j) hmem')
  · -- Diagonal entries of R are positive real numbers
    intro k
    have hinner_eq : @inner 𝕜 _ _ (u k) (v k) = (‖gramSchmidt 𝕜 b k‖ : 𝕜) := by
      have hpos : 0 < ‖gramSchmidt 𝕜 b k‖ :=
        norm_pos_iff.mpr (gramSchmidt_ne_zero (𝕜 := 𝕜) k b.linearIndependent)
      have hvk : v k = b k := by simp [b]
      rw [hvk]
      have hgs_eq : @inner 𝕜 _ _ (gramSchmidt 𝕜 b k) (b k) = (‖gramSchmidt 𝕜 b k‖ ^ 2 : 𝕜) := by
        have hdef := gramSchmidt_def 𝕜 b k
        have hbk : b k = gramSchmidt 𝕜 b k +
            ∑ j ∈ Finset.Iio k, (𝕜 ∙ gramSchmidt 𝕜 b j).starProjection (b k) := by
          rw [hdef]; abel
        rw [hbk, inner_add_right, inner_sum]
        have hzero : ∑ j ∈ Finset.Iio k, @inner 𝕜 _ _ (gramSchmidt 𝕜 b k)
            ((𝕜 ∙ gramSchmidt 𝕜 b j).starProjection (b k)) = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          have hjk : k ≠ j := (Finset.mem_Iio.mp hj).ne'
          have hmem : (𝕜 ∙ gramSchmidt 𝕜 b j).starProjection (b k) ∈ (𝕜 ∙ gramSchmidt 𝕜 b j) :=
            Submodule.starProjection_apply_mem _ _
          rw [Submodule.mem_span_singleton] at hmem
          rcases hmem with ⟨c, hc⟩
          rw [← hc, inner_smul_right, gramSchmidt_orthogonal 𝕜 b hjk, mul_zero]
        rw [hzero, add_zero, inner_self_eq_norm_sq_to_K]
      have hu : u k = gramSchmidtNormed 𝕜 b k :=
        gramSchmidtOrthonormalBasis_apply (by simp) (by
          rw [gramSchmidtNormed, smul_ne_zero_iff]
          exact ⟨by simp [norm_ne_zero_iff.mpr (gramSchmidt_ne_zero (𝕜 := 𝕜) k b.linearIndependent)],
                 gramSchmidt_ne_zero (𝕜 := 𝕜) k b.linearIndependent⟩)
      rw [hu]
      simp only [gramSchmidtNormed, inner_smul_left]
      rw [hgs_eq]
      simp only [map_inv₀, RCLike.conj_ofReal, sq]
      have hne : (‖gramSchmidt 𝕜 b k‖ : 𝕜) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp [hne]
    change 0 < RCLike.re (@inner 𝕜 _ _ (u k) (v k)) ∧
      @inner 𝕜 _ _ (u k) (v k) = (RCLike.re (@inner 𝕜 _ _ (u k) (v k)) : 𝕜)
    rw [hinner_eq]
    constructor
    · simpa [RCLike.ofReal_re] using
        norm_pos_iff.mpr (gramSchmidt_ne_zero (𝕜 := 𝕜) k b.linearIndependent)
    · simp [RCLike.ofReal_re]
  · -- A = Q * R
    ext i k
    have hsum := u.sum_repr' (v k)
    have hrep := congrFun (congrArg WithLp.ofLp hsum) i
    simpa [Q, R, v, Matrix.mul_apply, mul_comm] using hrep.symm

-- Zone 3: Primary Target Theorems (Hadamard's Determinant Inequality and Equality Characterization)

/--
**Hadamard's Determinant Inequality**: For any `n × n` matrix `A` over `𝕜 ∈ {ℝ, ℂ}`,
`‖det A‖ ≤ ∏ k, ‖v_k‖`, where `v_k` is the `k`-th column of `A`.
-/
theorem hadamard_det_ineq
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖A.det‖ ≤ ∏ k : Fin n, colNorm A k := by
  by_cases hdet : A.det = 0
  · rw [hdet, norm_zero]
    exact Finset.prod_nonneg (fun k _ => colNorm_nonneg A k)
  · rcases exists_qr_of_det_ne_zero A hdet with ⟨Q, R, hQ, htri, _, hA⟩
    have hdetQ : ‖Q.det‖ = 1 := norm_det_eq_one_of_conjTranspose_mul_self Q hQ
    have hdetR : R.det = ∏ k : Fin n, R k k := Matrix.det_of_isUpperTriangular htri
    calc
      ‖A.det‖ = ‖(Q * R).det‖ := by rw [hA]
      _ = ‖Q.det * R.det‖ := by rw [Matrix.det_mul]
      _ = ‖Q.det‖ * ‖R.det‖ := norm_mul _ _
      _ = ‖R.det‖ := by rw [hdetQ, one_mul]
      _ = ∏ k : Fin n, ‖R k k‖ := by rw [hdetR, norm_prod]
      _ ≤ ∏ k : Fin n, colNorm R k := by
        refine real_prod_le_prod Finset.univ (fun k => ‖R k k‖) (fun k => colNorm R k)
          (fun k _ => norm_nonneg _) (fun k _ => ?_)
        have hsq : ‖R k k‖ ^ 2 ≤ colNorm R k ^ 2 := by
          rw [colNorm_sq]
          exact Finset.single_le_sum (fun j _ => sq_nonneg ‖R j k‖) (Finset.mem_univ k)
        nlinarith [norm_nonneg (R k k), colNorm_nonneg R k]
      _ = ∏ k : Fin n, colNorm (Q * R) k := by
        refine Finset.prod_congr rfl (fun k _ => ?_)
        exact (colNorm_mul_eq_of_conjTranspose_mul_self Q R hQ k).symm
      _ = ∏ k : Fin n, colNorm A k := by rw [← hA]

/--
**Equality Characterization for Hadamard's Determinant Inequality**:
`‖det A‖ = ∏ k, ‖v_k‖` holds if and only if either `A` has a zero column,
or the columns of `A` are pairwise orthogonal.
-/
theorem hadamard_det_eq_iff
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜) :
    ‖A.det‖ = ∏ k : Fin n, colNorm A k ↔
      (∃ m : Fin n, ∀ j : Fin n, A j m = 0) ∨
      (∀ j k : Fin n, j ≠ k → colInner A j k = 0) := by
  constructor
  · intro heq
    by_cases hdet : A.det = 0
    · left
      rw [hdet, norm_zero] at heq
      have hprod : ∏ k : Fin n, colNorm A k = 0 := heq.symm
      rw [Finset.prod_eq_zero_iff] at hprod
      rcases hprod with ⟨m, _, hm⟩
      exact ⟨m, (colNorm_eq_zero_iff A m).mp hm⟩
    · right
      rcases exists_qr_of_det_ne_zero A hdet with ⟨Q, R, hQ, htri, hdiag, hA⟩
      have hdetQ : ‖Q.det‖ = 1 := norm_det_eq_one_of_conjTranspose_mul_self Q hQ
      have hdetR : R.det = ∏ k : Fin n, R k k := Matrix.det_of_isUpperTriangular htri
      have hprod_eq : ∏ k : Fin n, ‖R k k‖ = ∏ k : Fin n, colNorm R k := by
        calc
          ∏ k : Fin n, ‖R k k‖ = ‖R.det‖ := by rw [hdetR, norm_prod]
          _ = ‖Q.det‖ * ‖R.det‖ := by rw [hdetQ, one_mul]
          _ = ‖(Q * R).det‖ := by rw [← norm_mul, ← Matrix.det_mul]
          _ = ‖A.det‖ := by rw [← hA]
          _ = ∏ k : Fin n, colNorm A k := heq
          _ = ∏ k : Fin n, colNorm (Q * R) k := by rw [hA]
          _ = ∏ k : Fin n, colNorm R k :=
            Finset.prod_congr rfl (fun k _ => colNorm_mul_eq_of_conjTranspose_mul_self Q R hQ k)
      have hle : ∀ k : Fin n, ‖R k k‖ ≤ colNorm R k := by
        intro k
        have hsq : ‖R k k‖ ^ 2 ≤ colNorm R k ^ 2 := by
          rw [colNorm_sq]
          exact Finset.single_le_sum (fun j _ => sq_nonneg ‖R j k‖) (Finset.mem_univ k)
        nlinarith [norm_nonneg (R k k), colNorm_nonneg R k]
      have hpos : ∀ k : Fin n, 0 < ‖R k k‖ := by
        intro k
        rw [(hdiag k).2, RCLike.norm_ofReal, abs_of_pos (hdiag k).1]
        exact (hdiag k).1
      have hterm_eq : ∀ k : Fin n, ‖R k k‖ = colNorm R k := by
        intro k
        by_contra hne
        have hlt : ‖R k k‖ < colNorm R k := lt_of_le_of_ne (hle k) hne
        have hprod_lt : ∏ i : Fin n, ‖R i i‖ < ∏ i : Fin n, colNorm R i :=
          real_prod_lt_prod Finset.univ (fun i => ‖R i i‖) (fun i => colNorm R i)
            (fun i _ => hpos i) (fun i _ => hle i) ⟨k, Finset.mem_univ k, hlt⟩
        exact hprod_lt.ne hprod_eq
      have hR_diag : ∀ j k : Fin n, j ≠ k → R j k = 0 := by
        intro j k hjk
        rcases lt_or_gt_of_ne hjk with _hlt | hgt
        · have hsq_eq : ‖R k k‖ ^ 2 = ∑ i : Fin n, ‖R i k‖ ^ 2 := by
            rw [← colNorm_sq, hterm_eq k]
          have hsum_zero : ∑ i ∈ Finset.univ.erase k, ‖R i k‖ ^ 2 = 0 := by
            have := Finset.add_sum_erase Finset.univ (fun i : Fin n => ‖R i k‖ ^ 2)
              (Finset.mem_univ k)
            linarith
          have hj_mem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩
          have hj_sq : ‖R j k‖ ^ 2 = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum_zero j hj_mem
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj_sq)
        · exact htri hgt
      intro j k hjk
      have hAA : colInner A j k = (Rᴴ * R) k j := by
        have hmul : ((Q * R)ᴴ * (Q * R)) k j = (Rᴴ * R) k j := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc Qᴴ Q R, hQ, Matrix.one_mul]
        rw [hA]
        calc
          colInner (Q * R) j k = ((Q * R)ᴴ * (Q * R)) k j := by
            simp [colInner, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
          _ = (Rᴴ * R) k j := hmul
      rw [hAA]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hik : i = k
      · subst hik
        rw [hR_diag i j hjk.symm, mul_zero]
      · rw [hR_diag i k hik, star_zero, zero_mul]
  · intro horth
    rcases horth with hzero | hperp
    · rcases hzero with ⟨m, hm⟩
      have hnorm0 : colNorm A m = 0 := (colNorm_eq_zero_iff A m).mpr hm
      have hprod0 : ∏ k : Fin n, colNorm A k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ m) hnorm0
      have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero m hm
      rw [hdet0, norm_zero, hprod0]
    · by_cases hzero : ∃ m : Fin n, ∀ j : Fin n, A j m = 0
      · rcases hzero with ⟨m, hm⟩
        have hnorm0 : colNorm A m = 0 := (colNorm_eq_zero_iff A m).mpr hm
        have hprod0 : ∏ k : Fin n, colNorm A k = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ m) hnorm0
        have hdet0 : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero m hm
        rw [hdet0, norm_zero, hprod0]
      · push Not at hzero
        have hpos : ∀ k : Fin n, 0 < colNorm A k := by
          intro k
          refine lt_of_le_of_ne (colNorm_nonneg A k) ?_
          intro h
          rcases hzero k with ⟨j, hj⟩
          exact hj ((colNorm_eq_zero_iff A k).mp h.symm j)
        let U : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of (fun i j => A i j / (colNorm A j : 𝕜))
        let D : Matrix (Fin n) (Fin n) 𝕜 := Matrix.diagonal (fun j => (colNorm A j : 𝕜))
        have hA : A = U * D := by
          ext i j
          rw [Matrix.mul_diagonal]
          simp only [U, Matrix.of_apply]
          have hne : (colNorm A j : 𝕜) ≠ 0 := by exact_mod_cast (hpos j).ne'
          field_simp [hne]
        have hU : Uᴴ * U = 1 := by
          ext j k
          rw [Matrix.mul_apply, Matrix.one_apply]
          simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply]
          by_cases hjk : j = k
          · subst hjk
            simp only [ite_true]
            have hne : (colNorm A j : 𝕜) ≠ 0 := by exact_mod_cast (hpos j).ne'
            have hsum : ∑ i : Fin n, starRingEnd 𝕜 (A i j) * A i j = ((colNorm A j : 𝕜) ^ 2) := by
              have hsq : colNorm A j ^ 2 = ∑ i : Fin n, ‖A i j‖ ^ 2 := colNorm_sq A j
              have hcast : ((colNorm A j : 𝕜) ^ 2) = ∑ i : Fin n, ((‖A i j‖ : 𝕜) ^ 2) := by
                exact_mod_cast hsq
              rw [hcast]
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [mul_comm, RCLike.mul_conj]
            calc
              ∑ i : Fin n, star (A i j / (colNorm A j : 𝕜)) * (A i j / (colNorm A j : 𝕜))
                  = (∑ i : Fin n, starRingEnd 𝕜 (A i j) * A i j) / ((colNorm A j : 𝕜) ^ 2) := by
                    simp [RCLike.conj_ofReal, div_mul_div_comm, ← Finset.sum_div, sq]
              _ = ((colNorm A j : 𝕜) ^ 2) / ((colNorm A j : 𝕜) ^ 2) := by rw [hsum]
              _ = 1 := div_self (pow_ne_zero 2 hne)
          · simp only [ite_eq_right hjk]
            have hkj : colInner A k j = 0 := hperp k j (Ne.symm hjk)
            have hsum : ∑ i : Fin n, starRingEnd 𝕜 (A i j) * A i k = 0 := by
              simpa [colInner, mul_comm] using hkj
            calc
              ∑ i : Fin n, star (A i j / (colNorm A j : 𝕜)) * (A i k / (colNorm A k : 𝕜))
                  = (∑ i : Fin n, starRingEnd 𝕜 (A i j) * A i k) /
                      ((colNorm A j : 𝕜) * (colNorm A k : 𝕜)) := by
                    simp [RCLike.conj_ofReal, div_mul_div_comm, ← Finset.sum_div]
              _ = 0 := by rw [hsum, zero_div]
        have hdetU : ‖U.det‖ = 1 := norm_det_eq_one_of_conjTranspose_mul_self U hU
        calc
          ‖A.det‖ = ‖(U * D).det‖ := by rw [hA]
          _ = ‖U.det * D.det‖ := by rw [Matrix.det_mul]
          _ = ‖U.det‖ * ‖D.det‖ := norm_mul _ _
          _ = ‖D.det‖ := by rw [hdetU, one_mul]
          _ = ‖∏ k : Fin n, (colNorm A k : 𝕜)‖ := by rw [Matrix.det_diagonal]
          _ = ∏ k : Fin n, ‖(colNorm A k : 𝕜)‖ := norm_prod _ _
          _ = ∏ k : Fin n, colNorm A k := by
            refine Finset.prod_congr rfl (fun k _ => ?_)
            rw [RCLike.norm_ofReal, abs_of_pos (hpos k)]

/--
**Entrywise Hadamard Bound**: If `0 ≤ c` and `‖A j k‖ ≤ c` for all `j, k`, then
`‖det A‖ ≤ c ^ n * n ^ (n / 2)`.
-/
theorem hadamard_entrywise_bound
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (c : ℝ) (hc : 0 ≤ c) (hbound : ∀ j k : Fin n, ‖A j k‖ ≤ c) :
    ‖A.det‖ ≤ c ^ n * (n : ℝ) ^ ((n : ℝ) / 2) := by
  have hcol : ∀ k : Fin n, colNorm A k ≤ c * Real.sqrt n := by
    intro k
    unfold colNorm
    calc
      Real.sqrt (∑ j : Fin n, ‖A j k‖ ^ 2)
          ≤ Real.sqrt (∑ _j : Fin n, c ^ 2) := by
            apply Real.sqrt_le_sqrt
            apply Finset.sum_le_sum
            intro j _
            exact pow_le_pow_left₀ (norm_nonneg _) (hbound j k) 2
      _ = Real.sqrt ((n : ℝ) * c ^ 2) := by simp
      _ = Real.sqrt (c ^ 2) * Real.sqrt (n : ℝ) := by rw [mul_comm, Real.sqrt_mul (sq_nonneg c)]
      _ = c * Real.sqrt n := by rw [Real.sqrt_sq hc]
  calc
    ‖A.det‖ ≤ ∏ k : Fin n, colNorm A k := hadamard_det_ineq A
    _ ≤ ∏ _k : Fin n, (c * Real.sqrt n) :=
      real_prod_le_prod Finset.univ (fun k => colNorm A k) (fun _ => c * Real.sqrt n)
        (fun k _ => colNorm_nonneg A k) (fun k _ => hcol k)
    _ = (c * Real.sqrt n) ^ n := by simp
    _ = c ^ n * (Real.sqrt n) ^ n := mul_pow _ _ _
    _ = c ^ n * (n : ℝ) ^ ((n : ℝ) / 2) := by
      congr 1
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      ring

-- Zone 4: Non-Vacuity Witness
/--
For `n = 2`, the matrix `A = !![1, 1; 0, 1]` over `ℝ` satisfies strict inequality
`‖det A‖ = 1 < ∏ k, colNorm A k`, while the identity matrix `1` achieves equality
`‖det 1‖ = ∏ k, colNorm 1 k`.
-/
theorem hadamard_non_vacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![(1 : ℝ), 1; 0, 1]
    let I : Matrix (Fin 2) (Fin 2) ℝ := 1
    ‖A.det‖ < ∏ k : Fin 2, colNorm A k ∧
    ‖I.det‖ = ∏ k : Fin 2, colNorm I k := by
  dsimp only
  constructor
  · have hdet : (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_fin_two]
      norm_num
    rw [hdet, Real.norm_eq_abs, abs_one, Fin.prod_univ_two]
    unfold colNorm
    simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs]
    norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  · rw [Matrix.det_one, Real.norm_eq_abs, abs_one, Fin.prod_univ_two]
    unfold colNorm
    simp only [Fin.sum_univ_two, Matrix.one_apply, Real.norm_eq_abs]
    norm_num

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
