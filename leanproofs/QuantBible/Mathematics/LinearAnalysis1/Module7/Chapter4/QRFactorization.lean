-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 4 — Isometries, Unitary Operators, and Matrix Factorization
# Target: Theorem: QR Factorization
# Markdown Proof: [[Proof of QR Factorization]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 7.E
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜 ∈ {ℝ, ℂ}` is formalized via `[RCLike 𝕜]`.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

open scoped Matrix BigOperators InnerProductSpace

section QRFactorization

/--
Extracts the `k`-th column of an `n × n` matrix as a vector in `EuclideanSpace 𝕜 (Fin n)`.
-/
private abbrev matCol {𝕜 : Type*} [RCLike 𝕜] {n : ℕ} (A : Matrix (Fin n) (Fin n) 𝕜) (k : Fin n) :
    EuclideanSpace 𝕜 (Fin n) :=
  WithLp.toLp 2 (fun i => A i k)

/--
Verifies that a matrix `Q` whose columns form an orthonormal family in
`EuclideanSpace 𝕜 (Fin n)` lies in `Matrix.unitaryGroup (Fin n) 𝕜`.
-/
private lemma mem_unitaryGroup_of_orthonormal_cols
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) 𝕜)
    (h_on : Orthonormal 𝕜 (matCol Q)) :
    Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext j k
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h_inner : ⟪matCol Q j, matCol Q k⟫_𝕜 = if j = k then (1 : 𝕜) else 0 :=
    (orthonormal_iff_ite.mp h_on) j k
  have h_eq : ∑ i : Fin n, star Q j i * Q i k = ⟪matCol Q j, matCol Q k⟫_𝕜 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.star_apply, mul_comm]
  rw [h_eq, h_inner]

/--
Establishes that the columns of a unitary matrix form an orthonormal family in
`EuclideanSpace 𝕜 (Fin n)`.
-/
private lemma orthonormal_cols_of_mem_unitaryGroup
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Q : Matrix (Fin n) (Fin n) 𝕜)
    (h_unit : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜) :
    Orthonormal 𝕜 (matCol Q) := by
  rw [Matrix.mem_unitaryGroup_iff'] at h_unit
  rw [orthonormal_iff_ite]
  intro j k
  have h_entry := congr_fun (congr_fun h_unit j) k
  rw [Matrix.mul_apply, Matrix.one_apply] at h_entry
  have h_eq : ⟪matCol Q j, matCol Q k⟫_𝕜 = ∑ i : Fin n, star Q j i * Q i k := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.star_apply, mul_comm]
  rw [h_eq, h_entry]

/--
Expresses the `(i, k)` entry of `Q * R` via the column-linear-combination identity.
-/
private lemma matCol_mul
    {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    (Q R : Matrix (Fin n) (Fin n) 𝕜) (k : Fin n) :
    matCol (Q * R) k = ∑ j : Fin n, R j k • matCol Q j := by
  ext i
  simp [matCol, Matrix.mul_apply, mul_comm]

/--
Establishes the existence and uniqueness of the QR factorization for every square
matrix over `𝕜 ∈ {ℝ, ℂ}` with linearly independent columns.
-/
theorem qr_factorization
    {𝕜 : Type*} [RCLike 𝕜]
    (n : ℕ)
    (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) 𝕜)
    (h_lin : LinearIndependent 𝕜 (matCol A)) :
    ∃! p : Matrix (Fin n) (Fin n) 𝕜 × Matrix (Fin n) (Fin n) 𝕜,
      p.1 ∈ Matrix.unitaryGroup (Fin n) 𝕜 ∧
      (∀ j k : Fin n, k < j → p.2 j k = 0) ∧
      (∀ k : Fin n, ∃ r : ℝ, 0 < r ∧ p.2 k k = (r : 𝕜)) ∧
      A = p.1 * p.2 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  -- Milestone 1: Apply Gram-Schmidt to the linearly independent columns of A.
  let v : Fin n → EuclideanSpace 𝕜 (Fin n) := matCol A
  let e : Fin n → EuclideanSpace 𝕜 (Fin n) :=
    InnerProductSpace.gramSchmidtNormed 𝕜 v
  have h_e_on : Orthonormal 𝕜 e :=
    InnerProductSpace.gramSchmidtNormed_orthonormal h_lin
  have h_e_span : ∀ k : Fin n,
      Submodule.span 𝕜 (v '' Set.Iic k) = Submodule.span 𝕜 (e '' Set.Iic k) := by
    intro k
    have h_le :
        Submodule.span 𝕜 (e '' Set.Iic k) ≤ Submodule.span 𝕜 (v '' Set.Iic k) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact Submodule.smul_mem _ _ (InnerProductSpace.gramSchmidt_mem_span 𝕜 v (Set.mem_Iic.mp hi))
    have h_card_v :
        Module.finrank 𝕜 (Submodule.span 𝕜 (v '' Set.Iic k)) = (Finset.Iic k).card := by
      have h_sub : LinearIndependent 𝕜 (fun i : Set.Iic k => v i) :=
        h_lin.comp Subtype.val Subtype.val_injective
      have h_img : v '' Set.Iic k = Set.range (fun i : Set.Iic k => v i) := by
        ext x; simp
      rw [h_img, finrank_span_eq_card h_sub]
      simp [Fintype.card_ofFinset (Finset.Iic k)]
    have h_card_e :
        Module.finrank 𝕜 (Submodule.span 𝕜 (e '' Set.Iic k)) = (Finset.Iic k).card := by
      have h_sub : LinearIndependent 𝕜 (fun i : Set.Iic k => e i) :=
        h_e_on.linearIndependent.comp Subtype.val Subtype.val_injective
      have h_img : e '' Set.Iic k = Set.range (fun i : Set.Iic k => e i) := by
        ext x; simp
      rw [h_img, finrank_span_eq_card h_sub]
      simp [Fintype.card_ofFinset (Finset.Iic k)]
    exact (Submodule.eq_of_le_of_finrank_eq h_le (by rw [h_card_e, h_card_v])).symm
  -- Milestone 2: Construct Q from the orthonormal columns e and R from inner products.
  let Q : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => e j i
  let R : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun j k => ⟪e j, v k⟫_𝕜
  have h_Q_col : matCol Q = e := by
    funext j
    ext i
    simp [Q]
  have h_Q_unit : Q ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
    apply mem_unitaryGroup_of_orthonormal_cols
    simpa [h_Q_col] using h_e_on
  -- Milestone 3: Verify upper-triangularity of R.
  have h_R_upper : ∀ j k : Fin n, k < j → R j k = 0 := by
    intro j k hkj
    have h_vk_mem : v k ∈ Submodule.span 𝕜 (e '' Set.Iic k) := by
      rw [← h_e_span k]
      exact Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩
    have h_ortho : ∀ x ∈ Submodule.span 𝕜 (e '' Set.Iic k), ⟪e j, x⟫_𝕜 = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨i, hi, rfl⟩
        exact h_e_on.2 (ne_of_gt (lt_of_le_of_lt (Set.mem_Iic.mp hi) hkj))
      | zero => simp
      | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
      | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]
    exact h_ortho (v k) h_vk_mem
  -- Milestone 4: Verify strict positivity of the diagonal entries of R.
  have h_R_diag : ∀ k : Fin n, ∃ r : ℝ, 0 < r ∧ R k k = (r : 𝕜) := by
    intro k
    have h_gs_ne : InnerProductSpace.gramSchmidt 𝕜 v k ≠ 0 :=
      InnerProductSpace.gramSchmidt_ne_zero k h_lin
    have h_norm_pos : 0 < ‖InnerProductSpace.gramSchmidt 𝕜 v k‖ :=
      norm_pos_iff.mpr h_gs_ne
    refine ⟨‖InnerProductSpace.gramSchmidt 𝕜 v k‖, h_norm_pos, ?_⟩
    simp only [R, Matrix.of_apply, e]
    rw [InnerProductSpace.gramSchmidtNormed, inner_smul_left]
    have h_inner_eq :
        ⟪InnerProductSpace.gramSchmidt 𝕜 v k, v k⟫_𝕜 =
          ⟪InnerProductSpace.gramSchmidt 𝕜 v k, InnerProductSpace.gramSchmidt 𝕜 v k⟫_𝕜 := by
      conv_rhs => arg 3; rw [InnerProductSpace.gramSchmidt_def 𝕜 v k]
      rw [inner_sub_right, inner_sum]
      have h_zero :
          ∑ i ∈ Finset.Iio k,
            ⟪InnerProductSpace.gramSchmidt 𝕜 v k,
              (𝕜 ∙ InnerProductSpace.gramSchmidt 𝕜 v i).starProjection (v k)⟫_𝕜 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have h_mem :
            (𝕜 ∙ InnerProductSpace.gramSchmidt 𝕜 v i).starProjection (v k) ∈
              𝕜 ∙ InnerProductSpace.gramSchmidt 𝕜 v i :=
          Submodule.coe_mem _
        rcases Submodule.mem_span_singleton.mp h_mem with ⟨c, hc⟩
        rw [← hc, inner_smul_right,
          InnerProductSpace.gramSchmidt_orthogonal 𝕜 v (ne_of_gt (Finset.mem_Iio.mp hi)),
          mul_zero]
      rw [h_zero, sub_zero]
    rw [h_inner_eq, inner_self_eq_norm_sq_to_K]
    have h_ne : (‖InnerProductSpace.gramSchmidt 𝕜 v k‖ : 𝕜) ≠ 0 := by
      exact_mod_cast ne_of_gt h_norm_pos
    field_simp [h_ne]
    simp [h_ne]
  -- Milestone 5: Verify A = Q * R via orthonormal basis expansion.
  let b : OrthonormalBasis (Fin n) 𝕜 (EuclideanSpace 𝕜 (Fin n)) :=
    OrthonormalBasis.mkOfOrthogonalEqBot h_e_on (by
      have h_card : Module.finrank 𝕜 (EuclideanSpace 𝕜 (Fin n)) = Fintype.card (Fin n) := by
        simp [finrank_euclideanSpace]
      rw [h_e_on.linearIndependent.span_eq_top_of_card_eq_finrank h_card.symm,
        Submodule.top_orthogonal_eq_bot])
  have h_A_eq_QR : A = Q * R := by
    ext i k
    have h_exp := b.sum_repr' (v k)
    have h_col_eq : matCol A k = matCol (Q * R) k := by
      rw [matCol_mul, h_Q_col]
      have h_rhs : ∑ j : Fin n, R j k • e j = ∑ j : Fin n, ⟪b j, v k⟫_𝕜 • b j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [R, b]
      rw [h_rhs]
      exact h_exp.symm
    exact congr_fun (congr_arg WithLp.ofLp h_col_eq) i
  -- Milestone 6: Prove uniqueness by induction / inner-product comparison.
  refine ⟨(Q, R), ⟨h_Q_unit, h_R_upper, h_R_diag, h_A_eq_QR⟩, ?_⟩
  rintro ⟨Q', R'⟩ ⟨h_Q'_unit, h_R'_upper, h_R'_diag, h_A_eq_Q'R'⟩
  have h_q_on : Orthonormal 𝕜 (matCol Q') := orthonormal_cols_of_mem_unitaryGroup Q' h_Q'_unit
  have h_v_eq_q : ∀ k : Fin n, v k = ∑ j ∈ Finset.Iic k, R' j k • matCol Q' j := by
    intro k
    have h_col_eq : v k = ∑ j : Fin n, R' j k • matCol Q' j := by
      have := congr_arg (fun M => matCol M k) h_A_eq_Q'R'
      simpa [v, matCol_mul] using this
    rw [h_col_eq]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_Iic, not_le] at hj
    rw [show R' j k = 0 from h_R'_upper j k hj, zero_smul]
  have h_span_eq : ∀ k : Fin n,
      Submodule.span 𝕜 (v '' Set.Iic k) = Submodule.span 𝕜 ((matCol Q') '' Set.Iic k) := by
    intro k
    have h_le :
        Submodule.span 𝕜 (v '' Set.Iic k) ≤ Submodule.span 𝕜 ((matCol Q') '' Set.Iic k) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [h_v_eq_q i]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨j, le_trans (Finset.mem_Iic.mp hj) hi, rfl⟩
    have h_card_v :
        Module.finrank 𝕜 (Submodule.span 𝕜 (v '' Set.Iic k)) = (Finset.Iic k).card := by
      have h_sub : LinearIndependent 𝕜 (fun i : Set.Iic k => v i) :=
        h_lin.comp Subtype.val Subtype.val_injective
      have h_img : v '' Set.Iic k = Set.range (fun i : Set.Iic k => v i) := by
        ext x; simp
      rw [h_img, finrank_span_eq_card h_sub]
      simp [Fintype.card_ofFinset (Finset.Iic k)]
    have h_card_q :
        Module.finrank 𝕜 (Submodule.span 𝕜 ((matCol Q') '' Set.Iic k)) = (Finset.Iic k).card := by
      have h_sub : LinearIndependent 𝕜 (fun i : Set.Iic k => matCol Q' i) :=
        h_q_on.linearIndependent.comp Subtype.val Subtype.val_injective
      have h_img : (matCol Q') '' Set.Iic k = Set.range (fun i : Set.Iic k => matCol Q' i) := by
        ext x; simp
      rw [h_img, finrank_span_eq_card h_sub]
      simp [Fintype.card_ofFinset (Finset.Iic k)]
    exact Submodule.eq_of_le_of_finrank_eq h_le (by rw [h_card_v, h_card_q])
  have h_inner_pos : ∀ k : Fin n, ∃ r : ℝ, 0 < r ∧ ⟪matCol Q' k, v k⟫_𝕜 = (r : 𝕜) := by
    intro k
    obtain ⟨r, hr_pos, hr_eq⟩ := h_R'_diag k
    refine ⟨r, hr_pos, ?_⟩
    rw [h_v_eq_q k, inner_sum]
    have h_sum_eq :
        ∑ j ∈ Finset.Iic k, ⟪matCol Q' k, R' j k • matCol Q' j⟫_𝕜 = R' k k := by
      rw [Finset.sum_eq_single k]
      · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h_q_on.1 k]
        simp
      · intro j _ hjk
        rw [inner_smul_right, h_q_on.2 (Ne.symm hjk), mul_zero]
      · intro hk
        exact absurd (Finset.mem_Iic.mpr le_rfl) hk
    rw [h_sum_eq]
    exact hr_eq
  -- Show Q' = Q column by column using the orthogonality characterization of Gram-Schmidt.
  have h_Q'_eq_Q : Q' = Q := by
    ext i k
    suffices h_col : matCol Q' k = e k by
      have := congr_fun (congr_arg WithLp.ofLp h_col) i
      simpa [Q] using this
    have h_mem : matCol Q' k ∈ Submodule.span 𝕜 (e '' Set.Iic k) := by
      rw [← h_e_span k, h_span_eq k]
      exact Submodule.subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩
    have h_orth : ∀ j : Fin n, j < k → ⟪e j, matCol Q' k⟫_𝕜 = 0 := by
      intro j hjk
      have h_ej_mem : e j ∈ Submodule.span 𝕜 ((matCol Q') '' Set.Iic j) := by
        rw [← h_span_eq j, h_e_span j]
        exact Submodule.subset_span ⟨j, Set.mem_Iic.mpr le_rfl, rfl⟩
      have h_ortho : ∀ x ∈ Submodule.span 𝕜 ((matCol Q') '' Set.Iic j), ⟪x, matCol Q' k⟫_𝕜 = 0 := by
        intro x hx
        induction hx using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨m, hm, rfl⟩
          exact h_q_on.2 (ne_of_lt (lt_of_le_of_lt (Set.mem_Iic.mp hm) hjk))
        | zero => simp
        | add y z _ _ hy hz => rw [inner_add_left, hy, hz, add_zero]
        | smul c y _ hy => rw [inner_smul_left, hy, mul_zero]
      exact h_ortho (e j) h_ej_mem
    -- Expand q_k in the orthonormal basis b; all coordinates except k vanish.
    have h_exp := b.sum_repr' (matCol Q' k)
    have h_c_eq : matCol Q' k = ⟪e k, matCol Q' k⟫_𝕜 • e k := by
      have h_sum_single :
          ∑ j : Fin n, ⟪b j, matCol Q' k⟫_𝕜 • b j = ⟪b k, matCol Q' k⟫_𝕜 • b k := by
        apply Finset.sum_eq_single k
        · intro j _ hjk
          rcases lt_or_gt_of_ne hjk with hlt | hgt
          · simp [b, h_orth j hlt]
          · have h_zero : ⟪e j, matCol Q' k⟫_𝕜 = 0 := by
              have h_o : ∀ x ∈ Submodule.span 𝕜 (e '' Set.Iic k), ⟪e j, x⟫_𝕜 = 0 := by
                intro x hx
                induction hx using Submodule.span_induction with
                | mem y hy =>
                  rcases hy with ⟨m, hm, rfl⟩
                  exact h_e_on.2 (ne_of_gt (lt_of_le_of_lt (Set.mem_Iic.mp hm) hgt))
                | zero => simp
                | add y z _ _ hy hz => rw [inner_add_right, hy, hz, add_zero]
                | smul c y _ hy => rw [inner_smul_right, hy, mul_zero]
              exact h_o (matCol Q' k) h_mem
            simp [b, h_zero]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      simpa [b] using h_exp.symm.trans h_sum_single
    -- Determine the scalar factor ⟪e k, matCol Q' k⟫_𝕜 = 1 from unit norm and positivity.
    obtain ⟨r', hr'_pos, hr'_eq⟩ := h_inner_pos k
    obtain ⟨r, hr_pos, hr_eq⟩ := h_R_diag k
    have h_vk_inner : ⟪matCol Q' k, v k⟫_𝕜 = starRingEnd 𝕜 ⟪e k, matCol Q' k⟫_𝕜 * R k k := by
      conv_lhs => rw [h_c_eq]
      rw [inner_smul_left]
      rfl
    have h_scalar : ⟪e k, matCol Q' k⟫_𝕜 = 1 := by
      rw [hr'_eq, hr_eq] at h_vk_inner
      have h_r_ne : (r : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
      have h_conj : starRingEnd 𝕜 ⟪e k, matCol Q' k⟫_𝕜 = ((r' / r : ℝ) : 𝕜) := by
        rw [RCLike.ofReal_div]
        exact eq_div_of_mul_eq h_r_ne h_vk_inner.symm
      have h_self : ⟪e k, matCol Q' k⟫_𝕜 = ((r' / r : ℝ) : 𝕜) := by
        have := congr_arg (starRingEnd 𝕜) h_conj
        simpa using this
      have h_norm : ‖⟪e k, matCol Q' k⟫_𝕜‖ = 1 := by
        have h1 : ‖matCol Q' k‖ = 1 := h_q_on.1 k
        rw [h_c_eq, norm_smul, h_e_on.1 k, mul_one] at h1
        exact h1
      rw [h_self, RCLike.norm_ofReal, abs_of_pos (div_pos hr'_pos hr_pos)] at h_norm
      rw [h_self, h_norm]
      simp
    rw [h_c_eq, h_scalar, one_smul]
  have h_R'_eq_R : R' = R := by
    have h_Q_left : Qᴴ * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp h_Q_unit
    calc
      R' = 1 * R' := (Matrix.one_mul R').symm
      _ = (Qᴴ * Q) * R' := by rw [h_Q_left]
      _ = Qᴴ * (Q * R') := Matrix.mul_assoc _ _ _
      _ = Qᴴ * (Q' * R') := by rw [h_Q'_eq_Q]
      _ = Qᴴ * A := by rw [h_A_eq_Q'R']
      _ = Qᴴ * (Q * R) := by rw [h_A_eq_QR]
      _ = (Qᴴ * Q) * R := (Matrix.mul_assoc _ _ _).symm
      _ = 1 * R := by rw [h_Q_left]
      _ = R := Matrix.one_mul R
  exact Prod.ext h_Q'_eq_Q h_R'_eq_R

/--
Certifies that all premises of `qr_factorization` are jointly satisfiable for
`n = 2` and `𝕜 = ℝ` using the non-identity matrix `[[0, 1], [1, 1]]`.
-/
lemma qr_factorization_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ),
      0 < 2 ∧
      LinearIndependent ℝ (matCol A) ∧
      A ≠ 0 ∧
      A ≠ 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 1]
  refine ⟨A, by norm_num, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congr_fun (congr_arg WithLp.ofLp hg) 0
    have h1 := congr_fun (congr_arg WithLp.ofLp hg) 1
    simp [A, matCol, Fin.sum_univ_two] at h0 h1
    intro i
    fin_cases i <;> dsimp <;> linarith
  · intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [A] at h01
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A] at h00

end QRFactorization

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.qr_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qr_factorization

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.qr_factorization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qr_factorization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
