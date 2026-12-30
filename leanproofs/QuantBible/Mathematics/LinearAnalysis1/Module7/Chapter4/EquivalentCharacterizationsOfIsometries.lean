import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 4
  (Isometries, Unitary Operators, and Matrix Factorization)
# Target: Theorem: Equivalent Characterizations of Isometries
# Markdown Proof: [[Proof of Equivalent Characterizations of Isometries]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 7.58
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized uniformly over `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]`, `[NormedAddCommGroup W]`, `[InnerProductSpace 𝕜 W]`,
  `[FiniteDimensional 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

open scoped RealInnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expresses the Euclidean inner product of two columns of the matrix of `S`
with respect to orthonormal bases `e` and `f` as the inner product of the
images `S (e k)` and `S (e r)` in `W`.
-/
private lemma matrix_column_inner_eq_image_inner
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {n m : ℕ}
    (S : V →ₗ[𝕜] W)
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (f : OrthonormalBasis (Fin m) 𝕜 W)
    (k r : Fin n) :
    inner 𝕜
      ((WithLp.equiv 2 (Fin m → 𝕜)).symm (fun j => LinearMap.toMatrix e.toBasis f.toBasis S j k))
      ((WithLp.equiv 2 (Fin m → 𝕜)).symm (fun j => LinearMap.toMatrix e.toBasis f.toBasis S j r)) =
    inner 𝕜 (S (e k)) (S (e r)) := by
  have hk : S (e k) = ∑ j : Fin m, LinearMap.toMatrix e.toBasis f.toBasis S j k • f j := by
    simpa [LinearMap.toMatrix_apply, f.repr_apply_apply] using (f.sum_repr' (S (e k))).symm
  have hr : S (e r) = ∑ j : Fin m, LinearMap.toMatrix e.toBasis f.toBasis S j r • f j := by
    simpa [LinearMap.toMatrix_apply, f.repr_apply_apply] using (f.sum_repr' (S (e r))).symm
  rw [hk, hr, PiLp.inner_apply, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum]
  rw [Finset.sum_eq_single j]
  · simp [inner_smul_left, inner_smul_right, f.orthonormal.1 j, mul_comm]
  · intro i _ hij
    simp [inner_smul_left, inner_smul_right, f.orthonormal.2 hij.symm]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

-- Zone 5: Primary Target Theorem
/--
Establishes the equivalence of five characterizations of linear isometries between
finite-dimensional inner product spaces `V` and `W` over `𝕜 ∈ {ℝ, ℂ}` with respect
to orthonormal bases `e` of `V` and `f` of `W`:
(a) `S` preserves norms;
(b) `S^* S = id`;
(c) `S` preserves inner products;
(d) the images `(S (e k))` form an orthonormal family in `W`;
(e) the columns of the matrix of `S` with respect to `e` and `f` form an orthonormal
    family in `EuclideanSpace 𝕜 (Fin m)`.
-/
theorem equivalent_characterizations_of_isometries
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {n m : ℕ}
    (S : V →ₗ[𝕜] W)
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (f : OrthonormalBasis (Fin m) 𝕜 W) :
    List.TFAE
      [ ∀ v : V, ‖S v‖ = ‖v‖
      , LinearMap.adjoint S ∘ₗ S = LinearMap.id
      , ∀ u v : V, inner 𝕜 (S u) (S v) = inner 𝕜 u v
      , Orthonormal 𝕜 (fun k : Fin n => S (e k))
      , Orthonormal 𝕜 (fun k : Fin n =>
          (WithLp.equiv 2 (Fin m → 𝕜)).symm (fun j => LinearMap.toMatrix e.toBasis f.toBasis S j k))
      ] := by
  tfae_have 1 → 2 := by
    intro h_iso
    have h_inner_self : ∀ v : V, inner 𝕜 ((LinearMap.adjoint S ∘ₗ S) v) v = inner 𝕜 v v := by
      intro v
      calc
        inner 𝕜 ((LinearMap.adjoint S ∘ₗ S) v) v
            = inner 𝕜 (LinearMap.adjoint S (S v)) v := rfl
        _ = inner 𝕜 (S v) (S v) := LinearMap.adjoint_inner_left S v (S v)
        _ = (‖S v‖ : 𝕜) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (S v)
        _ = (‖v‖ : 𝕜) ^ 2 := by rw [h_iso v]
        _ = inner 𝕜 v v := (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v).symm
    have h_sa : LinearMap.IsSymmetric (LinearMap.id - LinearMap.adjoint S ∘ₗ S) := by
      intro x y
      simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply,
        inner_sub_left, inner_sub_right]
      congr 1
      calc
        inner 𝕜 (LinearMap.adjoint S (S x)) y
            = inner 𝕜 (S x) (S y) := LinearMap.adjoint_inner_left S y (S x)
        _ = inner 𝕜 x (LinearMap.adjoint S (S y)) := (LinearMap.adjoint_inner_right S x (S y)).symm
    have h_zero : LinearMap.id - LinearMap.adjoint S ∘ₗ S = 0 := by
      apply h_sa.inner_map_self_eq_zero.mp
      intro v
      rw [LinearMap.sub_apply, LinearMap.id_apply, inner_sub_left, h_inner_self v, sub_self]
    exact (sub_eq_zero.mp h_zero).symm
  tfae_have 2 → 3 := by
    intro h_adj u v
    calc
      inner 𝕜 (S u) (S v)
          = inner 𝕜 (LinearMap.adjoint S (S u)) v := (LinearMap.adjoint_inner_left S v (S u)).symm
      _ = inner 𝕜 ((LinearMap.adjoint S ∘ₗ S) u) v := rfl
      _ = inner 𝕜 (LinearMap.id u) v := by rw [h_adj]
      _ = inner 𝕜 u v := rfl
  tfae_have 3 → 4 := by
    intro h_ip
    rw [orthonormal_iff_ite]
    intro j k
    rw [h_ip (e j) (e k)]
    exact (orthonormal_iff_ite.mp e.orthonormal) j k
  tfae_have 4 → 5 := by
    intro h_onb
    rw [orthonormal_iff_ite]
    intro k r
    rw [matrix_column_inner_eq_image_inner S e f k r]
    exact (orthonormal_iff_ite.mp h_onb) k r
  tfae_have 5 → 1 := by
    intro h_cols v
    have h_onb : Orthonormal 𝕜 (fun k : Fin n => S (e k)) := by
      rw [orthonormal_iff_ite]
      intro k r
      rw [← matrix_column_inner_eq_image_inner S e f k r]
      exact (orthonormal_iff_ite.mp h_cols) k r
    have h_norm_sq : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
      have hv : S v = ∑ k : Fin n, inner 𝕜 (e k) v • S (e k) := by
        calc
          S v = S (∑ k : Fin n, inner 𝕜 (e k) v • e k) := by rw [e.sum_repr' v]
          _ = ∑ k : Fin n, inner 𝕜 (e k) v • S (e k) := by simp [map_sum, map_smul]
      have h_pyth : ‖∑ k : Fin n, inner 𝕜 (e k) v • S (e k)‖ ^ 2 =
          ∑ k : Fin n, ‖inner 𝕜 (e k) v‖ ^ 2 := by
        have h_K : (‖∑ k : Fin n, inner 𝕜 (e k) v • S (e k)‖ : 𝕜) ^ 2 =
            ∑ k : Fin n, (‖inner 𝕜 (e k) v‖ : 𝕜) ^ 2 := by
          rw [← inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), sum_inner]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_sum, Finset.sum_eq_single k]
          · rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜),
              h_onb.1 k, RCLike.ofReal_one, one_pow, mul_one, RCLike.conj_mul]
          · intro r _ hrk
            rw [inner_smul_left, inner_smul_right, h_onb.2 hrk.symm, mul_zero, mul_zero]
          · intro hk
            exact False.elim (hk (Finset.mem_univ k))
        exact_mod_cast h_K
      calc
        ‖S v‖ ^ 2 = ‖∑ k : Fin n, inner 𝕜 (e k) v • S (e k)‖ ^ 2 := by rw [hv]
        _ = ∑ k : Fin n, ‖inner 𝕜 (e k) v‖ ^ 2 := h_pyth
        _ = ‖v‖ ^ 2 := e.sum_sq_norm_inner_right v
    nlinarith [norm_nonneg (S v), norm_nonneg v]
  tfae_finish

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the standard inclusion `ℝ² → ℝ³`, `(x₁, x₂) ↦ (x₁, x₂, 0)`,
is a non-trivial isometry satisfying condition (a) of
`equivalent_characterizations_of_isometries`.
-/
lemma equivalent_characterizations_of_isometries_witness :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      (∀ v : EuclideanSpace ℝ (Fin 2), ‖S v‖ = ‖v‖) ∧
      (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ S v ≠ 0) := by
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun v => (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i =>
        if h : i.val < 2 then v ⟨i.val, h⟩ else 0)
      map_add' := by
        intro u v
        ext i
        change (if h : i.val < 2 then (u + v) ⟨i.val, h⟩ else 0) =
          (if h : i.val < 2 then u ⟨i.val, h⟩ else 0) +
          (if h : i.val < 2 then v ⟨i.val, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := by
        intro c v
        ext i
        change (if h : i.val < 2 then (c • v) ⟨i.val, h⟩ else 0) =
          c * (if h : i.val < 2 then v ⟨i.val, h⟩ else 0)
        split_ifs <;> simp }
  refine ⟨S, ?_, ?_⟩
  · intro v
    have h_sq : ‖S v‖ ^ 2 = ‖v‖ ^ 2 := by
      simp [S, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    nlinarith [norm_nonneg (S v), norm_nonneg v]
  · refine ⟨EuclideanSpace.single 0 1, ?_, ?_⟩
    · intro h
      have := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
      simp at this
    · intro h
      have := congr_arg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
      simp [S] at this

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.equivalent_characterizations_of_isometries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_isometries

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.equivalent_characterizations_of_isometries_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_characterizations_of_isometries_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
