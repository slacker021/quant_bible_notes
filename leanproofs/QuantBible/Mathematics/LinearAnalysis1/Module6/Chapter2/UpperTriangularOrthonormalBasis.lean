-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.FullLengthOrthonormalBases
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.GramSchmidtProcedure

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 2 - Orthonormal Bases
# Target: Theorem: Upper-Triangular Matrix with Respect to an Orthonormal Basis
# Markdown Proof: [[Proof of Upper-Triangular Matrix with Respect to an Orthonormal Basis]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 6.37
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]` encode the scalar field
  `𝔽 ∈ {ℝ, ℂ}` and the finite-dimensional inner product space `V` over `𝔽`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

open scoped Polynomial

-- Zone 4: Private Algebraic Helper Lemmas
/--
A matrix representation `toMatrix b b T` is upper triangular if and only if
every prefix span `span (b '' Iic k)` is invariant under `T`.
-/
private lemma isUpperTriangular_iff_span_Iic_invariant
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {n : ℕ}
    (b : Module.Basis (Fin n) 𝕜 V)
    (T : V →ₗ[𝕜] V) :
    (LinearMap.toMatrix b b T).IsUpperTriangular ↔
      ∀ k : Fin n, ∀ j : Fin n, j ≤ k → T (b j) ∈ Submodule.span 𝕜 (b '' Set.Iic k) := by
  constructor
  · intro h_ut k j hjk
    have h_repr : T (b j) = ∑ i : Fin n, (LinearMap.toMatrix b b T i j) • b i := by
      have := b.sum_repr (T (b j))
      rw [← this]
      simp [LinearMap.toMatrix_apply]
    rw [h_repr]
    refine Submodule.sum_mem _ ?_
    intro i _
    by_cases hij : i ≤ k
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hij, rfl⟩)
    · have hji : j < i := lt_of_le_of_lt hjk (lt_of_not_ge hij)
      have h_zero : LinearMap.toMatrix b b T i j = 0 := by
        exact h_ut hji
      rw [h_zero, zero_smul]
      exact Submodule.zero_mem _
  · intro h_inv i j hji
    have h_mem : T (b j) ∈ Submodule.span 𝕜 (b '' Set.Iic j) := h_inv j j le_rfl
    have h_coeff : b.repr (T (b j)) i = 0 := by
      have h_sub : Submodule.span 𝕜 (b '' Set.Iic j) ≤
          LinearMap.ker ((Finsupp.lapply i).comp b.repr.toLinearMap) := by
        rw [Submodule.span_le]
        rintro _ ⟨l, hlj, rfl⟩
        change b.repr (b l) i = 0
        rw [b.repr_self, Finsupp.single_apply]
        have hli : l ≠ i := ne_of_lt (lt_of_le_of_lt hlj hji)
        simp [hli]
      exact h_sub h_mem
    simpa [LinearMap.toMatrix_apply] using h_coeff

/--
For any finite-dimensional vector space `V` of dimension `n` over a field `𝕜`
and any operator `T : V →ₗ[𝕜] V` whose minimal polynomial splits over `𝕜`,
there exists a basis `v : Module.Basis (Fin n) 𝕜 V` such that every prefix
span `span (v '' Iic k)` is invariant under `T`.
-/
private lemma exists_flag_basis_of_minpoly_splits
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (n : ℕ)
    (h_dim : Module.finrank 𝕜 V = n)
    (T : V →ₗ[𝕜] V)
    (h_split : (minpoly 𝕜 T).Splits) :
    ∃ v : Module.Basis (Fin n) 𝕜 V,
      ∀ k : Fin n, ∀ j : Fin n, j ≤ k → T (v j) ∈ Submodule.span 𝕜 (v '' Set.Iic k) := by
  induction n generalizing V with
  | zero =>
    have : Subsingleton V := Module.finrank_zero_iff.mp h_dim
    refine ⟨Module.Basis.mk (v := Fin.elim0) (linearIndependent_empty_type) ?_, ?_⟩
    · intro x _
      rw [Subsingleton.elim x 0]
      exact Submodule.zero_mem _
    · intro k; exact k.elim0
  | succ m ih =>
    have h_pos : 0 < Module.finrank 𝕜 V := by omega
    have : Nontrivial V := Module.nontrivial_of_finrank_pos h_pos
    -- Since `minpoly 𝕜 T` has positive degree and splits, it has a root `μ` in `𝕜`.
    have h_deg_ne : (minpoly 𝕜 T).degree ≠ 0 := by
      have h_ne_one : minpoly 𝕜 T ≠ 1 := by
        intro h1
        have h_eval : Polynomial.aeval T (1 : 𝕜[X]) = 0 := h1 ▸ minpoly.aeval 𝕜 T
        simp at h_eval
      intro hd
      have h_eq := (Polynomial.eq_one_of_monic_natDegree_zero
        (minpoly.monic (LinearMap.isIntegral T)) (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hd.le))
      exact h_ne_one h_eq
    obtain ⟨μ, h_root⟩ := Polynomial.Splits.exists_eval_eq_zero h_split h_deg_ne
    -- Find a nonzero eigenvector `v0` for `μ` via `minpoly 𝕜 T`.
    have h_not_inj : ¬ Function.Injective (T - μ • (1 : V →ₗ[𝕜] V)) := by
      intro h_inj
      obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr h_root
      have h_aeval : (T - μ • (1 : V →ₗ[𝕜] V)) * Polynomial.aeval T q = 0 := by
        have := congrArg (Polynomial.aeval T) hq
        simp [Polynomial.aeval_mul, minpoly.aeval] at this
        simpa [Algebra.algebraMap_eq_smul_one] using this.symm
      have hq_zero : Polynomial.aeval T q = 0 := by
        ext x
        have hx : (T - μ • (1 : V →ₗ[𝕜] V)) (Polynomial.aeval T q x) = 0 := by
          have := LinearMap.congr_fun h_aeval x
          simpa [mul_apply_eq_comp] using this
        exact h_inj (by simpa using hx)
      have h_dvd : minpoly 𝕜 T ∣ q := minpoly.dvd 𝕜 T hq_zero
      have hq_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact minpoly.ne_zero (LinearMap.isIntegral T) hq
      have h_le : (minpoly 𝕜 T).natDegree ≤ q.natDegree := Polynomial.natDegree_le_of_dvd h_dvd hq_ne
      have h_eq_deg : (minpoly 𝕜 T).natDegree = q.natDegree + 1 := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hq_ne,
          Polynomial.natDegree_X_sub_C, add_comm]
      omega
    obtain ⟨v0, hv0_ne, hv0_eq⟩ : ∃ v0 : V, v0 ≠ 0 ∧ T v0 = μ • v0 := by
      have h_ker : ∃ v0 ∈ LinearMap.ker (T - μ • (1 : V →ₗ[𝕜] V)), v0 ≠ 0 := by
        by_contra h
        push Not at h
        apply h_not_inj
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        exact h
      obtain ⟨v0, hv0_ker, hv0_ne⟩ := h_ker
      refine ⟨v0, hv0_ne, ?_⟩
      have : (T - μ • (1 : V →ₗ[𝕜] V)) v0 = 0 := hv0_ker
      simpa [sub_eq_zero] using this
    -- Quotient by `span {v0}` and apply the induction hypothesis.
    let W : Submodule 𝕜 V := Submodule.span 𝕜 {v0}
    have hW_inv : ∀ w ∈ W, T w ∈ W := by
      intro w hw
      rw [Submodule.mem_span_singleton] at hw
      obtain ⟨c, rfl⟩ := hw
      rw [map_smul, hv0_eq, smul_comm]
      exact Submodule.smul_mem W μ (Submodule.smul_mem W c (Submodule.subset_span (Set.mem_singleton v0)))
    let Tq : (V ⧸ W) →ₗ[𝕜] (V ⧸ W) := W.mapQ W T (fun w hw => hW_inv w hw)
    have h_dim_W : Module.finrank 𝕜 W = 1 := finrank_span_singleton hv0_ne
    have h_dim_Q : Module.finrank 𝕜 (V ⧸ W) = m := by
      have h_add := Submodule.finrank_quotient_add_finrank W
      omega
    have h_split_Q : (minpoly 𝕜 Tq).Splits := by
      have h_ann : Polynomial.aeval Tq (minpoly 𝕜 T) = 0 := by
        apply LinearMap.ext
        intro x
        induction x using Submodule.Quotient.induction_on with
        | H v =>
          have h_comm : ∀ p : 𝕜[X], Polynomial.aeval Tq p (W.mkQ v) = W.mkQ (Polynomial.aeval T p v) := by
            intro p
            induction p using Polynomial.induction_on' with
            | add p1 p2 hp1 hp2 =>
              simp only [map_add, LinearMap.add_apply, hp1, hp2]
            | monomial k c =>
              simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
                smul_mul_assoc, one_mul, LinearMap.smul_apply, map_smul]
              have h_pow : ∀ r : ℕ, (Tq ^ r) (W.mkQ v) = W.mkQ ((T ^ r) v) := by
                intro r
                induction r with
                | zero => rfl
                | succ r hr =>
                  rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hr]
                  rfl
              rw [h_pow]
          change Polynomial.aeval Tq (minpoly 𝕜 T) (W.mkQ v) = 0
          rw [h_comm, minpoly.aeval, LinearMap.zero_apply, map_zero]
      exact Polynomial.Splits.of_dvd h_split (minpoly.ne_zero (LinearMap.isIntegral T))
        (minpoly.dvd 𝕜 Tq h_ann)
    obtain ⟨vq, hvq_inv⟩ := ih h_dim_Q Tq h_split_Q
    -- Lift the quotient basis to `V` and prepend `v0`.
    let lift : Fin m → V := fun i => (vq i).out
    let v_fun : Fin (m + 1) → V := Fin.cons v0 lift
    have h_mk_lift : ∀ i : Fin m, W.mkQ (lift i) = vq i := fun i => Quot.out_eq (vq i)
    have h_lin : LinearIndependent 𝕜 v_fun := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg_q : ∑ i : Fin m, g i.succ • vq i = 0 := by
        have := congrArg W.mkQ hg
        rw [Fin.sum_univ_succ, map_add, map_zero, map_smul] at this
        have hv0_q : W.mkQ v0 = 0 := (Submodule.Quotient.mk_eq_zero W).mpr (Submodule.subset_span (Set.mem_singleton v0))
        change g 0 • W.mkQ v0 + W.mkQ (∑ i : Fin m, g i.succ • v_fun i.succ) = 0 at this
        rw [hv0_q, smul_zero, zero_add, map_sum] at this
        simpa [v_fun, map_smul, h_mk_lift] using this
      have h_succ_zero : ∀ i : Fin m, g i.succ = 0 :=
        (Fintype.linearIndependent_iff.mp vq.linearIndependent) (fun i => g i.succ) hg_q
      have h_zero_term : g 0 • v0 = 0 := by
        rw [Fin.sum_univ_succ] at hg
        have h_sum_zero : ∑ i : Fin m, g i.succ • v_fun i.succ = 0 := by
          refine Finset.sum_eq_zero ?_
          intro i _
          rw [h_succ_zero i, zero_smul]
        rw [h_sum_zero, add_zero] at hg
        exact hg
      have h0_zero : g 0 = 0 := (smul_eq_zero.mp h_zero_term).resolve_right hv0_ne
      intro i
      refine Fin.cases h0_zero h_succ_zero i
    have h_card : Fintype.card (Fin (m + 1)) = Module.finrank 𝕜 V := by simp [h_dim]
    let v_basis : Module.Basis (Fin (m + 1)) 𝕜 V :=
      basisOfLinearIndependentOfCardEqFinrank h_lin h_card
    have hv_coe : ∀ i : Fin (m + 1), v_basis i = v_fun i := fun i => by
      simp [v_basis, coe_basisOfLinearIndependentOfCardEqFinrank]
    refine ⟨v_basis, ?_⟩
    intro k j hjk
    revert hjk
    refine Fin.cases ?_ (fun k' => ?_) k
    · intro hjk
      have hj0 : j = 0 := Fin.le_zero_iff.mp hjk
      rw [hj0, hv_coe 0]
      change T v0 ∈ Submodule.span 𝕜 (v_basis '' Set.Iic 0)
      rw [hv0_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Set.mem_Iic.mpr le_rfl, hv_coe 0⟩)
    · refine Fin.cases ?_ (fun j' => ?_) j
      · intro _
        rw [hv_coe 0]
        change T v0 ∈ Submodule.span 𝕜 (v_basis '' Set.Iic k'.succ)
        rw [hv0_eq]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, Set.mem_Iic.mpr (Fin.zero_le _), hv_coe 0⟩)
      · intro hjk
        have hj'k' : j' ≤ k' := Fin.succ_le_succ_iff.mp hjk
        have h_mem_q : Tq (vq j') ∈ Submodule.span 𝕜 (vq '' Set.Iic k') := hvq_inv k' j' hj'k'
        have h_pre : W.mkQ (T (lift j')) = Tq (vq j') := by
          rw [← h_mk_lift j']
          rfl
        have h_span_map : Submodule.span 𝕜 (vq '' Set.Iic k') =
            Submodule.map W.mkQ (Submodule.span 𝕜 (lift '' Set.Iic k')) := by
          rw [Submodule.map_span]
          congr 1
          ext x
          simp only [Set.mem_image]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨lift i, ⟨i, hi, rfl⟩, h_mk_lift i⟩
          · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
            exact ⟨i, hi, (h_mk_lift i).symm⟩
        rw [h_span_map, ← h_pre, Submodule.mem_map] at h_mem_q
        obtain ⟨u, hu_mem, hu_eq⟩ := h_mem_q
        have h_diff_mem : T (lift j') - u ∈ W := by
          rw [← Submodule.Quotient.mk_eq_zero W]
          change W.mkQ (T (lift j') - u) = 0
          rw [map_sub, hu_eq, sub_self]
        have h_sub_span : Submodule.span 𝕜 (lift '' Set.Iic k') ≤
            Submodule.span 𝕜 (v_basis '' Set.Iic k'.succ) := by
          rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          exact Submodule.subset_span ⟨i.succ, Fin.succ_le_succ_iff.mpr hi, hv_coe i.succ⟩
        have h_W_sub : W ≤ Submodule.span 𝕜 (v_basis '' Set.Iic k'.succ) := by
          rw [Submodule.span_le]
          rintro _ rfl
          exact Submodule.subset_span ⟨0, Fin.zero_le _, hv_coe 0⟩
        rw [hv_coe j'.succ]
        change T (lift j') ∈ Submodule.span 𝕜 (v_basis '' Set.Iic k'.succ)
        have : T (lift j') = (T (lift j') - u) + u := by abel
        rw [this]
        exact Submodule.add_mem _ (h_W_sub h_diff_mem) (h_sub_span hu_mem)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Let `V` be a finite-dimensional inner product space of dimension `n` over
`𝕜 ∈ {ℝ, ℂ}` and let `T : V →ₗ[𝕜] V` be a linear operator. Then `T` has an
upper-triangular matrix with respect to some orthonormal basis of `V` if and
only if the minimal polynomial of `T` splits into linear factors over `𝕜`.
-/
theorem upper_triangular_orthonormal_basis_iff_minpoly_splits
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (n : ℕ)
    (h_dim : Module.finrank 𝕜 V = n)
    (T : V →ₗ[𝕜] V) :
    (∃ b : OrthonormalBasis (Fin n) 𝕜 V,
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular) ↔
      (minpoly 𝕜 T).Splits := by
  constructor
  · rintro ⟨b, h_ut⟩
    let M : Matrix (Fin n) (Fin n) 𝕜 := LinearMap.toMatrix b.toBasis b.toBasis T
    have h_bt : M.BlockTriangular id := h_ut
    have h_charpoly_splits : M.charpoly.Splits := by
      rw [h_bt.charpoly_eq]
      refine Polynomial.Splits.prod (fun i _ => ?_)
      have h_deg : (M.toSquareBlock id i).charpoly.natDegree ≤ 1 := by
        rw [Matrix.charpoly_natDegree_eq_dim]
        have : Unique { j : Fin n // id j = i } :=
          ⟨⟨⟨i, rfl⟩⟩, fun ⟨j, hj⟩ => Subtype.ext hj⟩
        have h_card : Fintype.card {j : Fin n // id j = i} = 1 :=
          Fintype.card_unique
        exact h_card.le
      exact Polynomial.Splits.of_natDegree_le_one h_deg
    have h_aeval_M : Polynomial.aeval M M.charpoly = 0 := Matrix.aeval_self_charpoly M
    have h_aeval_T : Polynomial.aeval T M.charpoly = 0 := by
      have h_alg : LinearMap.toMatrixAlgEquiv b.toBasis T = M := rfl
      have := congrArg (LinearMap.toMatrixAlgEquiv b.toBasis).symm h_aeval_M
      rw [map_zero, ← h_alg, ← Polynomial.aeval_algHom_apply,
        AlgEquiv.symm_apply_apply] at this
      exact this
    have h_dvd : minpoly 𝕜 T ∣ M.charpoly := minpoly.dvd 𝕜 T h_aeval_T
    exact Polynomial.Splits.of_dvd h_charpoly_splits M.charpoly_monic.ne_zero h_dvd
  · intro h_split
    obtain ⟨v, hv_inv⟩ := exists_flag_basis_of_minpoly_splits n h_dim T h_split
    have h_gs := gram_schmidt_procedure n (fun i => v i) v.linearIndependent
    have h_on : Orthonormal 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 (fun i => v i)) := h_gs.2.1
    have h_span : ∀ i : Fin n,
        Submodule.span 𝕜 ((fun j => v j) '' Set.Iic i) =
          Submodule.span 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 (fun j => v j) '' Set.Iic i) :=
      h_gs.2.2
    obtain ⟨b, hb_eq⟩ := full_length_orthonormal_is_orthonormal_basis n h_dim
      (InnerProductSpace.gramSchmidtNormed 𝕜 (fun i => v i)) h_on
    refine ⟨b, ?_⟩
    rw [isUpperTriangular_iff_span_Iic_invariant]
    intro k j hjk
    have hb_span : Submodule.span 𝕜 (b.toBasis '' Set.Iic k) =
        Submodule.span 𝕜 ((fun i => v i) '' Set.Iic k) := by
      rw [h_span k]
      congr 1
      ext x
      simp [hb_eq]
    rw [hb_span]
    have h_bj_mem : b.toBasis j ∈ Submodule.span 𝕜 ((fun i => v i) '' Set.Iic k) := by
      rw [← hb_span]
      exact Submodule.subset_span ⟨j, hjk, rfl⟩
    have h_sub_inv : ∀ w ∈ Submodule.span 𝕜 ((fun i => v i) '' Set.Iic k),
        T w ∈ Submodule.span 𝕜 ((fun i => v i) '' Set.Iic k) := by
      intro w hw
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
      · rintro _ ⟨l, hlk, rfl⟩
        exact hv_inv k l hlk
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
    exact h_sub_inv (b.toBasis j) h_bj_mem

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `upper_triangular_orthonormal_basis_iff_minpoly_splits`
are jointly satisfiable on `ℝ²` with `T(x₁, x₂) = (3x₁ + x₂, 3x₂)` and the standard
orthonormal basis.
-/
lemma upper_triangular_orthonormal_basis_iff_minpoly_splits_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular ∧
      (minpoly ℝ T).Splits := by
  let b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let M : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 1], ![0, 3]]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toLin b.toBasis b.toBasis M
  have h_ut : (LinearMap.toMatrix b.toBasis b.toBasis T).IsUpperTriangular := by
    rw [show LinearMap.toMatrix b.toBasis b.toBasis T = M from
      LinearMap.toMatrix_toLin b.toBasis b.toBasis M]
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp_all [M]
  have h_dim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have h_splits : (minpoly ℝ T).Splits :=
    (upper_triangular_orthonormal_basis_iff_minpoly_splits 2 h_dim T).mp ⟨b, h_ut⟩
  exact ⟨T, b, h_dim, h_ut, h_splits⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.upper_triangular_orthonormal_basis_iff_minpoly_splits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upper_triangular_orthonormal_basis_iff_minpoly_splits

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.upper_triangular_orthonormal_basis_iff_minpoly_splits_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upper_triangular_orthonormal_basis_iff_minpoly_splits_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
