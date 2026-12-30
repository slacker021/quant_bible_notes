/-
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 2
# Target: Theorem: The Complex Spectral Theorem
# Markdown Proof: [[Proof of The Complex Spectral Theorem]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7, Theorem 7.31
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`,
  `[InnerProductSpace ℂ V]`, and `[FiniteDimensional ℂ V]`.
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.ToLin

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; canonical Mathlib inner product space types, `LinearMap.adjoint`,
-- `OrthonormalBasis`, and `LinearMap.toMatrix` are used directly.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that if a linear operator `T` has an orthonormal basis of eigenvectors, then
its adjoint shares the same orthonormal eigenbasis with conjugated eigenvalues.
-/
private lemma adjoint_apply_of_orthonormal_eigenbasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ}
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (μ : Fin n → ℂ)
    (h_eig : ∀ k : Fin n, T (e k) = μ k • e k)
    (k : Fin n) :
    LinearMap.adjoint T (e k) = (starRingEnd ℂ (μ k)) • e k := by
  have h_inner : ∀ j : Fin n,
      inner ℂ (LinearMap.adjoint T (e k)) (e j) =
        inner ℂ ((starRingEnd ℂ (μ k)) • e k) (e j) := by
    intro j
    rw [LinearMap.adjoint_inner_left, h_eig j, inner_smul_right, inner_smul_left]
    simp only [starRingEnd_apply, star_star]
    by_cases hkj : k = j
    · subst hkj
      simp
    · have h0 : inner ℂ (e k) (e j) = 0 := e.orthonormal.2 hkj
      simp [h0]
  have h_eq : ∀ w : V,
      inner ℂ (LinearMap.adjoint T (e k)) w =
        inner ℂ ((starRingEnd ℂ (μ k)) • e k) w := by
    intro w
    have hw := e.sum_repr w
    rw [← hw, inner_sum, inner_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [inner_smul_right, inner_smul_right, h_inner j]
  exact ext_inner_right ℂ h_eq

/--
Shows that if a normal operator `T` has an eigenvector `v` with eigenvalue `μ`, then
`v` is also an eigenvector of `T*` with eigenvalue `conj μ`.
-/
private lemma adjoint_apply_eigenvector_of_normal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T)
    (v : V) (μ : ℂ)
    (h_eig : T v = μ • v) :
    LinearMap.adjoint T v = (starRingEnd ℂ μ) • v := by
  set S : V →ₗ[ℂ] V := T - μ • LinearMap.id
  have h_adj_S : LinearMap.adjoint S = LinearMap.adjoint T - (starRingEnd ℂ μ) • LinearMap.id := by
    ext w
    refine ext_inner_right ℂ fun u => ?_
    rw [LinearMap.adjoint_inner_left]
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
    rw [LinearMap.adjoint_inner_left]
    simp only [starRingEnd_apply, star_star]
  have h_S_norm : LinearMap.adjoint S ∘ₗ S = S ∘ₗ LinearMap.adjoint S := by
    ext w
    change (LinearMap.adjoint S) (S w) = S ((LinearMap.adjoint S) w)
    rw [h_adj_S]
    simp only [S, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_sub, map_smul, smul_sub]
    have h_comm : LinearMap.adjoint T (T w) = T (LinearMap.adjoint T w) :=
      congrFun (congrArg DFunLike.coe h_norm) w
    rw [h_comm, smul_smul, smul_smul, mul_comm (starRingEnd ℂ μ) μ]
    abel
  have h_Sv : S v = 0 := by
    simp [S, h_eig]
  have h_norm_eq : ‖LinearMap.adjoint S v‖ ^ 2 = ‖S v‖ ^ 2 := by
    have h1 : inner ℂ (LinearMap.adjoint S v) (LinearMap.adjoint S v) =
        inner ℂ (S v) (S v) := by
      calc
        inner ℂ (LinearMap.adjoint S v) (LinearMap.adjoint S v)
            = inner ℂ (S (LinearMap.adjoint S v)) v := by
              rw [LinearMap.adjoint_inner_right]
        _ = inner ℂ ((S ∘ₗ LinearMap.adjoint S) v) v := rfl
        _ = inner ℂ ((LinearMap.adjoint S ∘ₗ S) v) v := by rw [h_S_norm]
        _ = inner ℂ (S v) (S v) := by
              simp only [LinearMap.comp_apply]
              rw [LinearMap.adjoint_inner_left]
    have h2 : (RCLike.re (inner ℂ (LinearMap.adjoint S v) (LinearMap.adjoint S v)) : ℝ) =
        RCLike.re (inner ℂ (S v) (S v)) := by rw [h1]
    rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h2
    exact h2
  have h_adj_Sv : LinearMap.adjoint S v = 0 := by
    have h0 : ‖LinearMap.adjoint S v‖ ^ 2 = 0 := by
      rw [h_norm_eq, h_Sv, norm_zero]
      norm_num
    have h0' : ‖LinearMap.adjoint S v‖ = 0 := sq_eq_zero_iff.mp h0
    exact norm_eq_zero.mp h0'
  rw [h_adj_S] at h_adj_Sv
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h_adj_Sv
  exact h_adj_Sv

/--
Proves by strong induction on `n = Module.finrank ℂ V` that every normal operator
on a finite-dimensional complex inner product space admits an orthonormal basis of
eigenvectors.
-/
private lemma exists_orthonormal_eigenbasis_of_normal
    (n : ℕ) :
    ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (_ : Module.finrank ℂ V = n)
      (T : V →ₗ[ℂ] V),
      LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T →
      ∃ e : OrthonormalBasis (Fin n) ℂ V, ∀ k : Fin n, ∃ μ : ℂ, T (e k) = μ • e k := by
  induction n with
  | zero =>
    intro V _ _ _ h_dim T _
    haveI : Subsingleton V := Module.finrank_zero_iff.mp h_dim
    have h_or : Orthonormal ℂ (Fin.elim0 : Fin 0 → V) := by
      refine ⟨fun i => i.elim0, fun i => i.elim0⟩
    refine ⟨OrthonormalBasis.mk h_or ?_, fun k => k.elim0⟩
    intro v _
    have hv : v = 0 := Subsingleton.elim v 0
    subst hv
    exact Submodule.zero_mem _
  | succ m ih =>
    intro V _ _ _ h_dim T h_norm
    have : Nontrivial V := Module.finrank_pos_iff.mp (by rw [h_dim]; exact Nat.succ_pos m)
    -- Milestone 1: Extract a unit eigenvector `v` of `T` with eigenvalue `μ`.
    obtain ⟨μ, h_has_eig⟩ := Module.End.exists_eigenvalue T
    obtain ⟨w, hw_mem, hw_ne⟩ := h_has_eig.exists_hasEigenvector
    have hw_eig : T w = μ • w := Module.End.mem_eigenspace_iff.mp hw_mem
    have hw_norm_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    set v : V := (‖w‖ : ℂ)⁻¹ • w
    have hv_norm : ‖v‖ = 1 := by
      simp [v, norm_smul, hw_norm_ne]
    have hv_eig : T v = μ • v := by
      change T ((‖w‖ : ℂ)⁻¹ • w) = μ • ((‖w‖ : ℂ)⁻¹ • w)
      rw [map_smul, hw_eig, smul_comm]
    have hv_adj_eig : LinearMap.adjoint T v = (starRingEnd ℂ μ) • v :=
      adjoint_apply_eigenvector_of_normal T h_norm v μ hv_eig
    -- Milestone 2: Restrict `T` to the orthogonal complement `U = (ℂ ∙ v)ᗮ`.
    set U : Submodule ℂ V := (ℂ ∙ v)ᗮ
    have h_U_inv : ∀ u ∈ U, T u ∈ U := by
      intro u hu
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hu ⊢
      rw [← LinearMap.adjoint_inner_right, hv_adj_eig, inner_smul_right, hu, mul_zero]
    have h_U_adj_inv : ∀ u ∈ U, LinearMap.adjoint T u ∈ U := by
      intro u hu
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hu ⊢
      rw [LinearMap.adjoint_inner_left, hv_eig, inner_smul_right, hu, mul_zero]
    set TU : U →ₗ[ℂ] U := T.restrict h_U_inv
    set TstarU : U →ₗ[ℂ] U := (LinearMap.adjoint T).restrict h_U_adj_inv
    have h_adj_TU : LinearMap.adjoint TU = TstarU := by
      refine LinearMap.ext fun u => ext_inner_right ℂ fun z => ?_
      rw [LinearMap.adjoint_inner_left]
      exact (LinearMap.adjoint_inner_left T z.val u.val).symm
    have h_TU_norm : LinearMap.adjoint TU ∘ₗ TU = TU ∘ₗ LinearMap.adjoint TU := by
      rw [h_adj_TU]
      ext u
      exact congrFun (congrArg DFunLike.coe h_norm) u.val
    have h_U_dim : Module.finrank ℂ U = m := by
      have h_span_dim : Module.finrank ℂ (ℂ ∙ v) = 1 :=
        finrank_span_singleton (fun h0 => by simp [h0] at hv_norm)
      have h_add := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ v)
      rw [h_dim, h_span_dim] at h_add
      change Module.finrank ℂ ↥(ℂ ∙ v)ᗮ = m
      omega
    -- Milestone 3: Apply the inductive hypothesis on `U` and adjoin `v`.
    obtain ⟨eU, heU⟩ := ih h_U_dim TU h_TU_norm
    let f : Fin (m + 1) → V := Fin.cons v (fun i => (eU i).1)
    have h_or : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases ?_ ?_ j
        · simp [f, inner_self_eq_norm_sq_to_K, hv_norm]
        · intro j'
          have h_mem : (eU j').val ∈ U := (eU j').property
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h_mem
          simp [f, h_mem, (Fin.succ_ne_zero j').symm]
      · intro i'
        refine Fin.cases ?_ ?_ j
        · have h_mem : (eU i').val ∈ U := (eU i').property
          rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at h_mem
          simp [f, h_mem, Fin.succ_ne_zero]
        · intro j'
          have h_inner := (orthonormal_iff_ite.mp eU.orthonormal) i' j'
          simpa [f, Fin.succ_inj] using h_inner
    have h_span : ⊤ ≤ Submodule.span ℂ (Set.range f) := by
      intro x _
      have h_proj : x - (inner ℂ v x) • v ∈ U := by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]
        simp
      have h_u_eq := eU.sum_repr ⟨x - (inner ℂ v x) • v, h_proj⟩
      have hx_eq : x = (inner ℂ v x) • v + ∑ i : Fin m, eU.repr ⟨x - (inner ℂ v x) • v, h_proj⟩ i • (eU i).1 := by
        have h_val := congrArg Subtype.val h_u_eq
        push_cast at h_val
        rw [h_val]
        abel
      rw [hx_eq]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
      · refine Submodule.sum_mem _ fun i _ => ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.succ, rfl⟩)
    refine ⟨OrthonormalBasis.mk h_or h_span, fun k => ?_⟩
    rw [OrthonormalBasis.coe_mk]
    refine Fin.cases ?_ ?_ k
    · exact ⟨μ, by simpa [f] using hv_eig⟩
    · intro i
      obtain ⟨μi, hμi⟩ := heU i
      refine ⟨μi, ?_⟩
      simpa [f, TU] using congrArg Subtype.val hμi

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Complex Spectral Theorem: for a linear operator `T` on a
finite-dimensional complex inner product space `V` of dimension `n`, the following
three conditions are equivalent:
1. `T` is normal (`T* T = T T*`).
2. `T` has a diagonal matrix with respect to some orthonormal basis of `V`.
3. `V` has an orthonormal basis consisting of eigenvectors of `T`.
-/
theorem complex_spectral_theorem
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    ((LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) ↔
      ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ j k : Fin (Module.finrank ℂ V), j ≠ k →
          LinearMap.toMatrix e.toBasis e.toBasis T j k = 0) ∧
    ((∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ j k : Fin (Module.finrank ℂ V), j ≠ k →
          LinearMap.toMatrix e.toBasis e.toBasis T j k = 0) ↔
      ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ k : Fin (Module.finrank ℂ V), ∃ μ : ℂ, T (e k) = μ • e k) := by
  -- Milestone 1: Prove equivalence between diagonal matrix in an orthonormal basis and orthonormal eigenbasis.
  have h_diag_iff_eig :
      (∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ j k : Fin (Module.finrank ℂ V), j ≠ k →
          LinearMap.toMatrix e.toBasis e.toBasis T j k = 0) ↔
      ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ k : Fin (Module.finrank ℂ V), ∃ μ : ℂ, T (e k) = μ • e k := by
    constructor
    · rintro ⟨e, h_diag⟩
      refine ⟨e, fun k => ⟨LinearMap.toMatrix e.toBasis e.toBasis T k k, ?_⟩⟩
      have h_repr : T (e k) = ∑ j, LinearMap.toMatrix e.toBasis e.toBasis T j k • e j := by
        simpa [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis] using
          (e.sum_repr (T (e k))).symm
      rw [h_repr, Finset.sum_eq_single k]
      · intro j _ hjk
        rw [h_diag j k hjk, zero_smul]
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    · rintro ⟨e, h_eig⟩
      choose μ hμ using h_eig
      refine ⟨e, fun j k hjk => ?_⟩
      simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
      rw [hμ k, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      have h_repr_k : e.toBasis.repr (e k) j = if j = k then 1 else 0 := by
        change (e.toBasis.repr (e.toBasis k)) j = if j = k then 1 else 0
        rw [Module.Basis.repr_self, Finsupp.single_apply]
        by_cases h : k = j
        · simp [h]
        · simp [h, Ne.symm h]
      simp [h_repr_k, hjk]
  -- Milestone 2: Prove normality implies existence of an orthonormal eigenbasis.
  have h_norm_imp_eig :
      LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T →
      ∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ k : Fin (Module.finrank ℂ V), ∃ μ : ℂ, T (e k) = μ • e k :=
    exists_orthonormal_eigenbasis_of_normal (Module.finrank ℂ V) rfl T
  -- Milestone 3: Prove orthonormal eigenbasis implies normality.
  have h_eig_imp_norm :
      (∃ e : OrthonormalBasis (Fin (Module.finrank ℂ V)) ℂ V,
        ∀ k : Fin (Module.finrank ℂ V), ∃ μ : ℂ, T (e k) = μ • e k) →
      LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T := by
    rintro ⟨e, h_eig⟩
    choose μ hμ using h_eig
    refine e.toBasis.ext fun k => ?_
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
    rw [hμ k, map_smul, adjoint_apply_of_orthonormal_eigenbasis T e μ hμ k,
      map_smul, hμ k, smul_smul, smul_smul, mul_comm]
  exact ⟨⟨fun h => h_diag_iff_eig.mpr (h_norm_imp_eig h),
          fun h => h_eig_imp_norm (h_diag_iff_eig.mp h)⟩,
         h_diag_iff_eig⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses and all three equivalent conditions of
`complex_spectral_theorem` are jointly satisfied by a non-trivial normal operator
on `ℂ²` (`(z₁, z₂) ↦ (-z₂, z₁)`).
-/
lemma complex_spectral_theorem_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      T ≠ 0 ∧
      LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T ∧
      (∃ e : OrthonormalBasis (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)))) ℂ
          (EuclideanSpace ℂ (Fin 2)),
        ∀ j k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))), j ≠ k →
          LinearMap.toMatrix e.toBasis e.toBasis T j k = 0) ∧
      (∃ e : OrthonormalBasis (Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)))) ℂ
          (EuclideanSpace ℂ (Fin 2)),
        ∀ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))), ∃ μ : ℂ, T (e k) = μ • e k) := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(z 1) else z 0)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  have h_ne : T ≠ 0 := by
    intro h0
    have h1 := congrFun (congrArg DFunLike.coe h0) (WithLp.toLp 2 ![1, 0])
    have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 1) h1
    simp [T] at h2
  have h_adj : ∀ z : EuclideanSpace ℂ (Fin 2),
      LinearMap.adjoint T z = WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then z 1 else -(z 0)) := by
    intro z
    refine ext_inner_right ℂ fun w => ?_
    rw [LinearMap.adjoint_inner_left]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T]
    ring
  have h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T := by
    ext z i
    simp only [LinearMap.comp_apply, h_adj, T]
    fin_cases i <;> simp
  have h_spec := complex_spectral_theorem T
  have h_diag := h_spec.1.mp h_norm
  have h_eig := h_spec.2.mp h_diag
  exact ⟨T, h_ne, h_norm, h_diag, h_eig⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.complex_spectral_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_spectral_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.complex_spectral_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_spectral_theorem_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
