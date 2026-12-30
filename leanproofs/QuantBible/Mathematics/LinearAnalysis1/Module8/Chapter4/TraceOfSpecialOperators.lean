-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.RCLike.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Chapter 4 - Trace of Operators
# Target: Propositions 1–5: Trace of Nilpotent, Projection, Invariant-Subspace/Quotient,
#   Direct-Sum, Dual, and Adjoint Operators
# Markdown Proof: [[Proof of Trace of Nilpotent, Projection, Dual, and Adjoint Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 10 (§10A)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[DecidableEq]` / `[Fintype]` for finite index types
  in the direct-sum specialization, `[RCLike 𝕜]` for the unified real/complex inner product space,
  and `[FiniteDimensional 𝕜 V]` where required by `LinearMap.adjoint`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter4

open LinearMap Module

section Proposition1

/--
Proposition 1: The trace of a nilpotent linear operator on a finite-dimensional vector space
over a field `F` is zero.
-/
theorem trace_of_nilpotent
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (N : V →ₗ[F] V)
    (h_nilp : IsNilpotent N) :
    LinearMap.trace F V N = 0 := by
  classical
  let b := Module.finBasis F V
  have h_mat_nilp : IsNilpotent (LinearMap.toMatrixAlgEquiv b N) := by
    obtain ⟨k, hk⟩ := h_nilp
    refine ⟨k, ?_⟩
    rw [← map_pow, hk, map_zero]
  have h_eq : LinearMap.trace F V N = Matrix.trace (LinearMap.toMatrix b b N) :=
    LinearMap.trace_eq_matrix_trace F b N
  have h_tr_nilp : IsNilpotent (Matrix.trace (LinearMap.toMatrix b b N)) :=
    Matrix.isNilpotent_trace_of_isNilpotent (M := LinearMap.toMatrix b b N) h_mat_nilp
  calc
    LinearMap.trace F V N = Matrix.trace (LinearMap.toMatrix b b N) := h_eq
    _ = 0 := h_tr_nilp.eq_zero

/--
Non-vacuity and non-degeneracy witness for `trace_of_nilpotent` on `F × F`:
the shift `(x₁, x₂) ↦ (x₂, 0)` is nilpotent, nonzero, and has trace zero.
-/
lemma trace_of_nilpotent_witness :
    ∃ (N : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)),
      IsNilpotent N ∧
      N ≠ 0 ∧
      LinearMap.trace ℂ (ℂ × ℂ) N = 0 := by
  let N : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun x => (x.2, 0)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  have h_nilp : IsNilpotent N := by
    refine ⟨2, ?_⟩
    ext <;> simp [N, pow_two]
  have h_ne : N ≠ 0 := by
    intro h
    have h1 := congr_arg (fun f : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) => (f (0, 1)).1) h
    simp [N] at h1
  refine ⟨N, h_nilp, h_ne, trace_of_nilpotent N h_nilp⟩

end Proposition1

section Proposition2

/--
Proposition 2: The trace of a projection (idempotent linear operator `P * P = P`) on a
finite-dimensional vector space over a field `F` equals the dimension of its range cast into `F`.
-/
theorem trace_of_projection
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (P : V →ₗ[F] V)
    (h_proj : P ∘ₗ P = P) :
    LinearMap.trace F V P = (Module.finrank F (LinearMap.range P) : F) := by
  classical
  have h_idem : ∀ x : V, P (P x) = P x := by
    intro x
    exact congr_arg (fun f : V →ₗ[F] V => f x) h_proj
  have h_is_compl : IsCompl (LinearMap.range P) (LinearMap.ker P) := by
    refine IsCompl.of_eq ?_ ?_
    · rw [eq_bot_iff]
      intro x ⟨⟨y, hy⟩, hx⟩
      rw [Submodule.mem_bot]
      have hx' : P x = 0 := hx
      rw [← hy, h_idem y, hy] at hx'
      exact hx'
    · rw [eq_top_iff]
      intro x _
      rw [Submodule.mem_sup]
      refine ⟨P x, ⟨x, rfl⟩, x - P x, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, h_idem x, sub_self]
  let bR := Module.finBasis F (LinearMap.range P)
  let bK := Module.finBasis F (LinearMap.ker P)
  let b := (bR.prod bK).map
    (Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) h_is_compl)
  have h_eq : LinearMap.trace F V P = Matrix.trace (LinearMap.toMatrix b b P) :=
    LinearMap.trace_eq_matrix_trace F b P
  rw [h_eq, Matrix.trace, Fintype.sum_sum_type]
  simp only [Matrix.diag_apply]
  have h_left : ∑ i : Fin (Module.finrank F (LinearMap.range P)),
      LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) =
      (Module.finrank F (LinearMap.range P) : F) := by
    have h_entry : ∀ i : Fin (Module.finrank F (LinearMap.range P)),
        LinearMap.toMatrix b b P (Sum.inl i) (Sum.inl i) = 1 := by
      intro i
      rw [LinearMap.toMatrix_apply]
      have hbi : b (Sum.inl i) = (bR i : V) := by
        simp [b, Basis.map_apply, Basis.prod_apply]
      rw [hbi]
      have hP : P (bR i : V) = (bR i : V) := by
        obtain ⟨y, hy⟩ := (bR i).property
        rw [← hy, h_idem y]
      rw [hP, ← hbi, b.repr_self, Finsupp.single_eq_same]
    simp [h_entry]
  have h_right : ∑ j : Fin (Module.finrank F (LinearMap.ker P)),
      LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
    have h_entry : ∀ j : Fin (Module.finrank F (LinearMap.ker P)),
        LinearMap.toMatrix b b P (Sum.inr j) (Sum.inr j) = 0 := by
      intro j
      rw [LinearMap.toMatrix_apply]
      have hbj : b (Sum.inr j) = (bK j : V) := by
        simp [b, Basis.map_apply, Basis.prod_apply]
      rw [hbj]
      have hP : P (bK j : V) = 0 := (bK j).property
      rw [hP, map_zero, Finsupp.coe_zero, Pi.zero_apply]
    simp [h_entry]
  rw [h_left, h_right, add_zero]

/--
Non-vacuity and non-degeneracy witness for `trace_of_projection` on `ℂ × ℂ`:
the coordinate projection `(x₁, x₂) ↦ (x₁, 0)` is idempotent, nonzero, not the identity,
and has trace equal to `1`.
-/
lemma trace_of_projection_witness :
    ∃ (P : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)),
      P ∘ₗ P = P ∧
      P ≠ 0 ∧
      P ≠ LinearMap.id ∧
      LinearMap.trace ℂ (ℂ × ℂ) P = (Module.finrank ℂ (LinearMap.range P) : ℂ) := by
  let P : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun x => (x.1, 0)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  have h_proj : P ∘ₗ P = P := by
    ext <;> simp [P]
  have h_ne0 : P ≠ 0 := by
    intro h
    have h1 := congr_arg (fun f : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) => (f (1, 0)).1) h
    simp [P] at h1
  have h_neid : P ≠ LinearMap.id := by
    intro h
    have h1 := congr_arg (fun f : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) => (f (0, 1)).2) h
    simp [P] at h1
  refine ⟨P, h_proj, h_ne0, h_neid, trace_of_projection P h_proj⟩

end Proposition2

section Proposition3

/--
Proposition 3 (Invariant Subspace and Quotient): If `U` is a `T`-invariant subspace of a
finite-dimensional vector space `V` over `F`, then
`trace(T) = trace(T|_U) + trace(T/U)`.
-/
theorem trace_eq_trace_restrict_add_trace_quotient
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V)
    (U : Submodule F V)
    (h_inv : ∀ x ∈ U, T x ∈ U) :
    LinearMap.trace F V T =
      LinearMap.trace F U (T.restrict h_inv) +
        LinearMap.trace F (V ⧸ U) (U.mapQ U T h_inv) := by
  classical
  have h_sub_map : Submodule.map T U ≤ U := by
    rintro _ ⟨x, hx, rfl⟩
    exact h_inv x hx
  have h_exact : LinearMap.trace F V T =
      LinearMap.trace F U (T.restrict h_inv) +
        LinearMap.trace F (V ⧸ U) (U.mapQ U T h_inv) := by
    let bU := Module.finBasis F U
    let bQ := Module.finBasis F (V ⧸ U)
    let liftQ : Fin (Module.finrank F (V ⧸ U)) → V := fun j =>
      (Submodule.mkQ_surjective U (bQ j)).choose
    have h_liftQ : ∀ j, U.mkQ (liftQ j) = bQ j := fun j =>
      (Submodule.mkQ_surjective U (bQ j)).choose_spec
    let W := Submodule.span F (Set.range liftQ)
    have h_li : LinearIndependent F liftQ := by
      have h_comp : LinearIndependent F (U.mkQ ∘ liftQ) := by
        have h_fun : (U.mkQ ∘ liftQ) = bQ := by
          ext j
          exact h_liftQ j
        rw [h_fun]
        exact bQ.linearIndependent
      exact LinearIndependent.of_comp U.mkQ h_comp
    have h_compl : IsCompl U W := by
      refine IsCompl.of_eq ?_ ?_
      · rw [eq_bot_iff]
        intro x ⟨hxU, hxW⟩
        rw [Submodule.mem_bot]
        change x ∈ Submodule.span F (Set.range liftQ) at hxW
        rw [Submodule.mem_span_range_iff_exists_fun] at hxW
        obtain ⟨c, hc⟩ := hxW
        have hq : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hxU
        rw [← hc, map_sum] at hq
        simp only [map_smul, h_liftQ] at hq
        have hc0 : c = 0 := by
          ext j
          exact Fintype.linearIndependent_iff.mp bQ.linearIndependent c hq j
        rw [← hc, hc0]
        simp
      · rw [eq_top_iff]
        intro x _
        rw [Submodule.mem_sup]
        have h_repr : U.mkQ x = ∑ j, bQ.repr (U.mkQ x) j • bQ j := (bQ.sum_repr (U.mkQ x)).symm
        let w : V := ∑ j, bQ.repr (U.mkQ x) j • liftQ j
        refine ⟨x - w, ?_, w, ?_, by abel⟩
        · rw [← Submodule.Quotient.mk_eq_zero U]
          change U.mkQ (x - w) = 0
          rw [map_sub, sub_eq_zero]
          change U.mkQ x = U.mkQ (∑ j, bQ.repr (U.mkQ x) j • liftQ j)
          rw [map_sum]
          simp only [map_smul, h_liftQ]
          exact h_repr
        · rw [Submodule.mem_span_range_iff_exists_fun]
          exact ⟨fun j => bQ.repr (U.mkQ x) j, rfl⟩
    let bW : Basis (Fin (Module.finrank F (V ⧸ U))) F W := Basis.span h_li
    let b := (bU.prod bW).map (Submodule.prodEquivOfIsCompl U W h_compl)
    rw [LinearMap.trace_eq_matrix_trace F b T,
        LinearMap.trace_eq_matrix_trace F bU (T.restrict h_inv),
        LinearMap.trace_eq_matrix_trace F bQ (U.mapQ U T h_inv)]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have hbi : b (Sum.inl i) = (bU i : V) := by
        simp [b, Basis.map_apply, Basis.prod_apply]
      rw [hbi]
      have hT : T (bU i : V) = ((T.restrict h_inv (bU i)) : V) := rfl
      rw [hT]
      change b.repr ((T.restrict h_inv (bU i)) : V) (Sum.inl i) =
        bU.repr (T.restrict h_inv (bU i)) i
      have h_sum : ((T.restrict h_inv (bU i)) : V) =
          ∑ k, bU.repr (T.restrict h_inv (bU i)) k • b (Sum.inl k) := by
        have hbk : ∀ k, b (Sum.inl k) = (bU k : V) := fun k => by
          simp [b, Basis.map_apply, Basis.prod_apply]
        simp_rw [hbk]
        have h1 := congr_arg Subtype.val (bU.sum_repr (T.restrict h_inv (bU i))).symm
        rw [Submodule.coe_sum] at h1
        exact h1
      rw [h_sum, map_sum]
      simp [Finsupp.single_apply]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      have hbj : b (Sum.inr j) = liftQ j := by
        have h1 : b (Sum.inr j) = ((bW j : W) : V) := by
          simp [b, Basis.map_apply, Basis.prod_apply]
        rw [h1]
        exact congr_arg Subtype.val (Basis.span_apply h_li j)
      rw [hbj]
      have h_repr_T : T (liftQ j) =
          ∑ k, b.repr (T (liftQ j)) k • b k := (b.sum_repr (T (liftQ j))).symm
      have h_apply_mkQ : U.mapQ U T h_inv (bQ j) =
          ∑ k : Fin (Module.finrank F (V ⧸ U)),
            b.repr (T (liftQ j)) (Sum.inr k) • bQ k := by
        calc
          U.mapQ U T h_inv (bQ j) = U.mapQ U T h_inv (U.mkQ (liftQ j)) := by rw [h_liftQ]
          _ = U.mkQ (T (liftQ j)) := rfl
          _ = U.mkQ (∑ k, b.repr (T (liftQ j)) k • b k) := by rw [← h_repr_T]
          _ = ∑ k, b.repr (T (liftQ j)) k • U.mkQ (b k) := by
              rw [map_sum]
              refine Finset.sum_congr rfl fun k _ => by rw [map_smul]
          _ = ∑ k : Fin (Module.finrank F U),
                b.repr (T (liftQ j)) (Sum.inl k) • U.mkQ (b (Sum.inl k)) +
              ∑ k : Fin (Module.finrank F (V ⧸ U)),
                b.repr (T (liftQ j)) (Sum.inr k) • U.mkQ (b (Sum.inr k)) := by
              rw [Fintype.sum_sum_type]
          _ = ∑ k : Fin (Module.finrank F (V ⧸ U)),
                b.repr (T (liftQ j)) (Sum.inr k) • bQ k := by
              have h_inl : ∀ k, U.mkQ (b (Sum.inl k)) = 0 := by
                intro k
                have : b (Sum.inl k) = (bU k : V) := by
                  simp [b, Basis.map_apply, Basis.prod_apply]
                rw [this]
                exact (Submodule.Quotient.mk_eq_zero U).mpr (bU k).property
              have h_inr : ∀ k, U.mkQ (b (Sum.inr k)) = bQ k := by
                intro k
                have : b (Sum.inr k) = liftQ k := by
                  have h1 : b (Sum.inr k) = ((bW k : W) : V) := by
                    simp [b, Basis.map_apply, Basis.prod_apply]
                  rw [h1]
                  exact congr_arg Subtype.val (Basis.span_apply h_li k)
                rw [this, h_liftQ]
              simp [h_inl, h_inr]
      rw [h_apply_mkQ, map_sum]
      simp [Finsupp.single_apply]
  exact h_exact

/--
Proposition 3 (Direct-Sum Specialization): If `V` decomposes as an internal direct sum of
`T`-invariant subspaces `U i`, then `trace(T) = ∑ i, trace(T|_{U i})`.
-/
theorem trace_eq_sum_trace_restrict
    {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    [Fintype ι] [DecidableEq ι]
    (T : V →ₗ[F] V)
    (U : ι → Submodule F V)
    (h_internal : DirectSum.IsInternal U)
    (h_inv : ∀ i, ∀ x ∈ U i, T x ∈ U i) :
    LinearMap.trace F V T = ∑ i : ι, LinearMap.trace F (U i) (T.restrict (h_inv i)) := by
  classical
  let bU : ∀ i : ι, Basis (Fin (Module.finrank F (U i))) F (U i) :=
    fun i => Module.finBasis F (U i)
  let b : Basis (Σ i : ι, Fin (Module.finrank F (U i))) F V :=
    DirectSum.IsInternal.collectedBasis h_internal bU
  rw [LinearMap.trace_eq_matrix_trace F b T]
  rw [Matrix.trace, Fintype.sum_sigma]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.trace_eq_matrix_trace F (bU i) (T.restrict (h_inv i))]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
  have hbi : b ⟨i, k⟩ = (bU i k : V) := by
    simp [b, DirectSum.IsInternal.collectedBasis_coe]
  rw [hbi]
  have h_sum : T (bU i k : V) =
      ∑ j : Fin (Module.finrank F (U i)),
        (bU i).repr (T.restrict (h_inv i) (bU i k)) j • b ⟨i, j⟩ := by
    have hbj : ∀ j, b ⟨i, j⟩ = (bU i j : V) := fun j => by
      simp [b, DirectSum.IsInternal.collectedBasis_coe]
    simp_rw [hbj]
    have h1 := congr_arg Subtype.val ((bU i).sum_repr (T.restrict (h_inv i) (bU i k))).symm
    rw [Submodule.coe_sum] at h1
    exact h1
  rw [h_sum, map_sum]
  simp [Finsupp.single_apply]

/--
Non-vacuity and non-degeneracy witness for `trace_eq_trace_restrict_add_trace_quotient` on
`ℂ × ℂ` with upper-triangular operator `T(x₁, x₂) = (i x₁ + x₂, 2 x₂)` and invariant line
`U = span(e₁)`.
-/
lemma trace_restrict_quotient_witness :
    ∃ (T : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) (U : Submodule ℂ (ℂ × ℂ)) (h_inv : ∀ x ∈ U, T x ∈ U),
      U ≠ ⊥ ∧
      U ≠ ⊤ ∧
      LinearMap.trace ℂ (ℂ × ℂ) T =
        LinearMap.trace ℂ U (T.restrict h_inv) +
          LinearMap.trace ℂ ((ℂ × ℂ) ⧸ U) (U.mapQ U T h_inv) := by
  let T : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun x => (Complex.I * x.1 + x.2, 2 * x.2)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun c x => by ext <;> simp <;> ring }
  let U : Submodule ℂ (ℂ × ℂ) := Submodule.span ℂ {(1, 0)}
  have h_inv : ∀ x ∈ U, T x ∈ U := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx ⊢
    obtain ⟨c, rfl⟩ := hx
    refine ⟨Complex.I * c, ?_⟩
    ext <;> simp [T]
  have h_ne_bot : U ≠ ⊥ := by
    intro h
    have hmem : ((1, 0) : ℂ × ℂ) ∈ U := Submodule.subset_span (Set.mem_singleton _)
    rw [h, Submodule.mem_bot] at hmem
    simp at hmem
  have h_ne_top : U ≠ ⊤ := by
    intro h
    have hmem : ((0, 1) : ℂ × ℂ) ∈ U := by rw [h]; trivial
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    have h2 := congr_arg Prod.snd hc
    simp at h2
  exact ⟨T, U, h_inv, h_ne_bot, h_ne_top, trace_eq_trace_restrict_add_trace_quotient T U h_inv⟩

end Proposition3

section Proposition4

/--
Proposition 4: The trace of the dual operator `T'` on the dual space `V'` equals the trace of `T`.
-/
theorem trace_of_dualMap
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : V →ₗ[F] V) :
    LinearMap.trace F (Module.Dual F V) T.dualMap = LinearMap.trace F V T := by
  classical
  let b := Module.finBasis F V
  let b' := b.dualBasis
  rw [LinearMap.trace_eq_matrix_trace F b' T.dualMap,
      LinearMap.trace_eq_matrix_trace F b T]
  have h_mat : LinearMap.toMatrix b' b' T.dualMap = (LinearMap.toMatrix b b T).transpose := by
    ext i j
    simp [LinearMap.toMatrix_apply, b', Basis.dualBasis_repr]
  rw [h_mat, Matrix.trace_transpose]

/--
Non-vacuity and non-degeneracy witness for `trace_of_dualMap` on `ℂ × ℂ`.
-/
lemma trace_of_dualMap_witness :
    ∃ (T : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)),
      T ≠ 0 ∧
      LinearMap.trace ℂ (Module.Dual ℂ (ℂ × ℂ)) T.dualMap = LinearMap.trace ℂ (ℂ × ℂ) T := by
  let T : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun x => (Complex.I * x.1 + x.2, 2 * x.2)
      map_add' := fun x y => by ext <;> simp <;> ring
      map_smul' := fun c x => by ext <;> simp <;> ring }
  have h_ne : T ≠ 0 := by
    intro h
    have h1 := congr_arg (fun f : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) => (f (0, 1)).2) h
    simp [T] at h1
  exact ⟨T, h_ne, trace_of_dualMap T⟩

end Proposition4

section Proposition5

/--
Proposition 5 (Adjoint Trace): On a finite-dimensional inner product space over `𝕜 ∈ {ℝ, ℂ}`,
`trace(T*) = star (trace(T))`.
-/
theorem trace_of_adjoint
    {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    LinearMap.trace 𝕜 V (LinearMap.adjoint T) = star (LinearMap.trace 𝕜 V T) := by
  classical
  let b := stdOrthonormalBasis 𝕜 V
  rw [LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis (LinearMap.adjoint T),
      LinearMap.trace_eq_matrix_trace 𝕜 b.toBasis T]
  have h_mat : LinearMap.toMatrix b.toBasis b.toBasis (LinearMap.adjoint T) =
      (LinearMap.toMatrix b.toBasis b.toBasis T).conjTranspose :=
    LinearMap.toMatrix_adjoint b b T
  rw [h_mat, Matrix.trace_conjTranspose]

/--
Proposition 5 (Self-Adjoint Trace): If `T` is self-adjoint (`T* = T`), then
`trace(T*) = trace(T)`.
-/
theorem trace_of_selfAdjoint
    {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_sa : LinearMap.adjoint T = T) :
    LinearMap.trace 𝕜 V (LinearMap.adjoint T) = LinearMap.trace 𝕜 V T := by
  rw [h_sa]

/--
Proposition 5 (Skew-Adjoint Trace over `ℂ`): If `T* = -T` on a finite-dimensional complex
inner product space, then the real part of `trace(T)` is zero (i.e. `trace(T) ∈ iℝ`).
-/
theorem trace_re_eq_zero_of_skewAdjoint_complex
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (h_skew : LinearMap.adjoint T = -T) :
    (LinearMap.trace ℂ V T).re = 0 := by
  have h_conj : star (LinearMap.trace ℂ V T) = -LinearMap.trace ℂ V T := by
    calc
      star (LinearMap.trace ℂ V T) = LinearMap.trace ℂ V (LinearMap.adjoint T) :=
        (trace_of_adjoint T).symm
      _ = LinearMap.trace ℂ V (-T) := by rw [h_skew]
      _ = -LinearMap.trace ℂ V T := map_neg _ _
  have h_re := congr_arg Complex.re h_conj
  simp at h_re
  linarith

/--
Proposition 5 (Skew-Adjoint Trace over `ℝ`): If `T* = -T` on a finite-dimensional real
inner product space, then `trace(T) = 0`.
-/
theorem trace_eq_zero_of_skewAdjoint_real
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V)
    (h_skew : LinearMap.adjoint T = -T) :
    LinearMap.trace ℝ V T = 0 := by
  have h_neg : LinearMap.trace ℝ V T = -LinearMap.trace ℝ V T := by
    calc
      LinearMap.trace ℝ V T = star (LinearMap.trace ℝ V T) := by simp
      _ = LinearMap.trace ℝ V (LinearMap.adjoint T) := (trace_of_adjoint T).symm
      _ = LinearMap.trace ℝ V (-T) := by rw [h_skew]
      _ = -LinearMap.trace ℝ V T := map_neg _ _
  linarith

/--
Non-vacuity and non-degeneracy witness for `trace_of_adjoint` on `EuclideanSpace ℂ (Fin 2)`.
-/
lemma trace_of_adjoint_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      T ≠ 0 ∧
      LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) (LinearMap.adjoint T) =
        star (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2)) T) := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    Complex.I • LinearMap.id
  have h_ne : T ≠ 0 := by
    intro h
    have h1 := congr_arg (fun f : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) =>
      f (EuclideanSpace.single 0 (1 : ℂ)) 0) h
    simp [T] at h1
  exact ⟨T, h_ne, trace_of_adjoint T⟩

end Proposition5

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_of_nilpotent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_nilpotent

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_of_nilpotent_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_nilpotent_witness

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_of_projection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_projection

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_of_projection_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_projection_witness

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_eq_trace_restrict_add_trace_quotient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_eq_trace_restrict_add_trace_quotient

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_eq_sum_trace_restrict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_eq_sum_trace_restrict

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_restrict_quotient_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_restrict_quotient_witness

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_of_dualMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_dualMap

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_of_dualMap_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_dualMap_witness

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_of_adjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_adjoint

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_of_selfAdjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_selfAdjoint

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_re_eq_zero_of_skewAdjoint_complex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_re_eq_zero_of_skewAdjoint_complex

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_eq_zero_of_skewAdjoint_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_eq_zero_of_skewAdjoint_real

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_of_adjoint_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms trace_of_adjoint_witness

end QuantBible.LinearAnalysis1.Module8.Chapter4
