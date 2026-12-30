-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 2 (The Spectral Theorem)
# Target: Theorem: Spectral Formula for the Moore-Penrose Pseudoinverse
# Markdown Proof: [[Proof of Spectral Formula for the Moore-Penrose Pseudoinverse of
  Orthonormally Diagonalizable Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, and `[CompleteSpace V]` (automatic
  from `FiniteDimensional 𝕜 V` over `RCLike 𝕜`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

open Submodule

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
section Definitions

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [FiniteDimensional 𝕜 V]

/--
Constructs the restricted linear equivalence `T|_{(ker T)ᗮ} : (ker T)ᗮ ≃ₗ[𝕜] range T`.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 6C.
-/
noncomputable def restrictedRangeEquiv (T : V →ₗ[𝕜] V) :
    (LinearMap.ker T)ᗮ ≃ₗ[𝕜] LinearMap.range T := by
  let f : (LinearMap.ker T)ᗮ →ₗ[𝕜] LinearMap.range T :=
    LinearMap.codRestrict (LinearMap.range T) (T.domRestrict (LinearMap.ker T)ᗮ) fun x =>
      ⟨x.val, rfl⟩
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y hxy
    have h_eq : T x.val = T y.val := congrArg Subtype.val hxy
    have h_sub : x.val - y.val ∈ LinearMap.ker T := by
      simp [LinearMap.mem_ker, map_sub, h_eq]
    have h_orth : x.val - y.val ∈ (LinearMap.ker T)ᗮ := Submodule.sub_mem _ x.property y.property
    have h_zero : x.val - y.val = 0 := by
      have h_inf : x.val - y.val ∈ LinearMap.ker T ⊓ (LinearMap.ker T)ᗮ := ⟨h_sub, h_orth⟩
      rwa [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at h_inf
    exact Subtype.ext (sub_eq_zero.mp h_zero)
  · rintro ⟨y, v, rfl⟩
    have h_compl : IsCompl (LinearMap.ker T) (LinearMap.ker T)ᗮ :=
      Submodule.isCompl_orthogonal (LinearMap.ker T)
    obtain ⟨u, hu, w, hw, huv⟩ := Submodule.mem_sup.mp (by rw [h_compl.sup_eq_top]; trivial : v ∈ LinearMap.ker T ⊔ (LinearMap.ker T)ᗮ)
    refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
    change T w = T v
    have hTu : T u = 0 := LinearMap.mem_ker.mp hu
    calc
      T w = T u + T w := by rw [hTu, zero_add]
      _ = T (u + w) := (map_add T u w).symm
      _ = T v := by rw [huv]

/--
Defines the Moore-Penrose pseudoinverse `T† := (T|_{(ker T)ᗮ})⁻¹ ∘ P_{range T}` of a
linear operator `T` on a finite-dimensional inner product space.

**Reference:** Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7.
-/
noncomputable def moorePenrosePseudoinverse (T : V →ₗ[𝕜] V) : V →ₗ[𝕜] V :=
  (LinearMap.ker T)ᗮ.subtype.comp
    ((restrictedRangeEquiv T).symm.toLinearMap.comp
      (LinearMap.range T).orthogonalProjectionOnto.toLinearMap)

/--
Verifies that `moorePenrosePseudoinverse` sends every vector in `(range T)ᗮ` to `0`.
-/
lemma moore_penrose_pseudoinverse_eq_zero_of_mem_range_orthogonal
    (T : V →ₗ[𝕜] V) (w : V) (hw : w ∈ (LinearMap.range T)ᗮ) :
    moorePenrosePseudoinverse T w = 0 := by
  have h_proj : (LinearMap.range T).orthogonalProjectionOnto w = 0 :=
    Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hw
  simp [moorePenrosePseudoinverse, h_proj]

/--
Verifies that `moorePenrosePseudoinverse` recovers `x ∈ (ker T)ᗮ` from `T x`.
-/
lemma moore_penrose_pseudoinverse_apply_map
    (T : V →ₗ[𝕜] V) (x : V) (hx : x ∈ (LinearMap.ker T)ᗮ) :
    moorePenrosePseudoinverse T (T x) = x := by
  have h_range : T x ∈ LinearMap.range T := ⟨x, rfl⟩
  have h_proj : (LinearMap.range T).orthogonalProjectionOnto (T x) = ⟨T x, h_range⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, h_range⟩
  have h_equiv : restrictedRangeEquiv T ⟨x, hx⟩ = ⟨T x, h_range⟩ := rfl
  have h_symm : (restrictedRangeEquiv T).symm ⟨T x, h_range⟩ = ⟨x, hx⟩ := by
    rw [← h_equiv]
    exact (restrictedRangeEquiv T).symm_apply_apply ⟨x, hx⟩
  simp [moorePenrosePseudoinverse, h_proj, h_symm]

end Definitions

-- Zone 4: Private Algebraic Helper Lemmas
section SpectralDecomposition

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  {n : ℕ}

/--
Characterizes the kernel of an orthonormally diagonalizable operator as the span of
eigenvectors corresponding to zero eigenvalues.
-/
private lemma ker_eq_span_zero
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (T : V →ₗ[𝕜] V)
    (lam : Fin n → 𝕜)
    (h_eig : ∀ j : Fin n, T (e j) = lam j • e j) :
    LinearMap.ker T = Submodule.span 𝕜 (e '' {j : Fin n | lam j = 0}) := by
  ext v
  constructor
  · intro hv
    have hTv : T v = 0 := LinearMap.mem_ker.mp hv
    have h_repr : v = ∑ j : Fin n, e.repr v j • e j := (e.sum_repr v).symm
    have h_map : T v = ∑ j : Fin n, (e.repr v j * lam j) • e j := by
      conv_lhs => rw [h_repr]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, h_eig j, smul_smul]
    have h_coeff : ∀ j : Fin n, e.repr v j * lam j = 0 := by
      intro j
      have h_eq : ∑ i : Fin n, (e.repr v i * lam i) • e i = 0 := by rw [← h_map, hTv]
      have h_inner : @inner 𝕜 V _ (e j) (∑ i : Fin n, (e.repr v i * lam i) • e i) = 0 := by
        rw [h_eq, inner_zero_right]
      rw [inner_sum] at h_inner
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] at h_inner
      simpa using h_inner
    rw [h_repr]
    refine Submodule.sum_mem _ fun j _ => ?_
    by_cases hj : lam j = 0
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · have h0 : e.repr v j = 0 := (mul_eq_zero.mp (h_coeff j)).resolve_right hj
      simp [h0]
  · intro hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨j, hj, rfl⟩
      rw [LinearMap.mem_ker, h_eig j, hj, zero_smul]
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      exact Submodule.smul_mem _ a hx

/--
Characterizes the range of an orthonormally diagonalizable operator as the span of
eigenvectors corresponding to nonzero eigenvalues.
-/
private lemma range_eq_span_nonzero
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (T : V →ₗ[𝕜] V)
    (lam : Fin n → 𝕜)
    (h_eig : ∀ j : Fin n, T (e j) = lam j • e j) :
    LinearMap.range T = Submodule.span 𝕜 (e '' {j : Fin n | lam j ≠ 0}) := by
  ext w
  constructor
  · rintro ⟨v, rfl⟩
    have h_repr : v = ∑ j : Fin n, e.repr v j • e j := (e.sum_repr v).symm
    rw [h_repr, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [map_smul, h_eig j, smul_smul]
    by_cases hj : lam j = 0
    · simp [hj]
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · intro hw
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, hj, rfl⟩
      refine ⟨(lam j)⁻¹ • e j, ?_⟩
      rw [map_smul, h_eig j, smul_smul, inv_mul_cancel₀ hj, one_smul]
    · exact Submodule.zero_mem _
    · intro x y _ _ hx hy
      exact Submodule.add_mem _ hx hy
    · intro a x _ hx
      exact Submodule.smul_mem _ a hx

/--
Shows that each eigenvector with nonzero eigenvalue belongs to `(ker T)ᗮ`.
-/
private lemma eigvec_mem_ker_orthogonal_of_ne_zero
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (T : V →ₗ[𝕜] V)
    (lam : Fin n → 𝕜)
    (h_eig : ∀ j : Fin n, T (e j) = lam j • e j)
    (k : Fin n)
    (hk : lam k ≠ 0) :
    e k ∈ (LinearMap.ker T)ᗮ := by
  rw [ker_eq_span_zero e T lam h_eig, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, hj, rfl⟩
    have hjk : j ≠ k := fun h => hk (h ▸ hj)
    rw [orthonormal_iff_ite.mp e.orthonormal j k]
    simp [hjk]
  · exact inner_zero_left _
  · intro x y _ _ hx hy
    rw [inner_add_left, hx, hy, add_zero]
  · intro a x _ hx
    rw [inner_smul_left, hx, mul_zero]

/--
Shows that each eigenvector with zero eigenvalue belongs to `(range T)ᗮ`.
-/
private lemma eigvec_mem_range_orthogonal_of_eq_zero
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (T : V →ₗ[𝕜] V)
    (lam : Fin n → 𝕜)
    (h_eig : ∀ j : Fin n, T (e j) = lam j • e j)
    (k : Fin n)
    (hk : lam k = 0) :
    e k ∈ (LinearMap.range T)ᗮ := by
  rw [range_eq_span_nonzero e T lam h_eig, Submodule.mem_orthogonal]
  intro u hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨j, hj, rfl⟩
    have hjk : j ≠ k := fun h => hj (h ▸ hk)
    rw [orthonormal_iff_ite.mp e.orthonormal j k]
    simp [hjk]
  · exact inner_zero_left _
  · intro x y _ _ hx hy
    rw [inner_add_left, hx, hy, add_zero]
  · intro a x _ hx
    rw [inner_smul_left, hx, mul_zero]

end SpectralDecomposition

-- Zone 5: Primary Target Theorem
section MainTheorem

/--
Establishes the spectral formula for the Moore-Penrose pseudoinverse of an orthonormally
diagonalizable operator on a nonzero finite-dimensional inner product space.
-/
theorem spectral_formula_moore_penrose_pseudoinverse
    {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    {n : ℕ}
    (h_pos : 0 < n)
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (T : V →ₗ[𝕜] V)
    (lam : Fin n → 𝕜)
    (h_eig : ∀ j : Fin n, T (e j) = lam j • e j)
    (k : Fin n) :
    moorePenrosePseudoinverse T (e k) =
      if lam k ≠ 0 then (lam k)⁻¹ • e k else 0 := by
  have _ : 0 < n := h_pos
  by_cases hk : lam k ≠ 0
  · -- Case 1: nonzero eigenvalue.
    rw [ite_eq_left hk]
    have h_orth : (lam k)⁻¹ • e k ∈ (LinearMap.ker T)ᗮ :=
      Submodule.smul_mem _ _ (eigvec_mem_ker_orthogonal_of_ne_zero e T lam h_eig k hk)
    have h_apply : T ((lam k)⁻¹ • e k) = e k := by
      calc
        T ((lam k)⁻¹ • e k) = (lam k)⁻¹ • T (e k) := map_smul T _ _
        _ = (lam k)⁻¹ • (lam k • e k) := by rw [h_eig k]
        _ = ((lam k)⁻¹ * lam k) • e k := smul_smul _ _ _
        _ = (1 : 𝕜) • e k := by rw [inv_mul_cancel₀ hk]
        _ = e k := one_smul _ _
    calc
      moorePenrosePseudoinverse T (e k)
          = moorePenrosePseudoinverse T (T ((lam k)⁻¹ • e k)) := by rw [h_apply]
      _ = (lam k)⁻¹ • e k :=
            moore_penrose_pseudoinverse_apply_map T ((lam k)⁻¹ • e k) h_orth
  · -- Case 2: zero eigenvalue.
    rw [ite_eq_right hk]
    push Not at hk
    have h_orth : e k ∈ (LinearMap.range T)ᗮ :=
      eigvec_mem_range_orthogonal_of_eq_zero e T lam h_eig k hk
    exact moore_penrose_pseudoinverse_eq_zero_of_mem_range_orthogonal T (e k) h_orth

end MainTheorem

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `spectral_formula_moore_penrose_pseudoinverse` are jointly
satisfiable by the operator `T(x₁, x₂) = (2x₁, 0)` on `EuclideanSpace ℝ (Fin 2)`.
-/
lemma spectral_formula_moore_penrose_pseudoinverse_witness :
    ∃ (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (lam : Fin 2 → ℝ),
      (0 : ℕ) < 2 ∧
      (∀ j : Fin 2, T (e j) = lam j • e j) ∧
      lam 0 ≠ 0 ∧
      lam 1 = 0 := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let lam : Fin 2 → ℝ := ![2, 0]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 2 => lam i * v i
      map_add' := fun u v => by
        ext i
        change lam i * (u i + v i) = lam i * u i + lam i * v i
        ring
      map_smul' := fun c v => by
        ext i
        change lam i * (c * v i) = c * (lam i * v i)
        ring }
  refine ⟨e, T, lam, by norm_num, ?_, by norm_num [lam], by norm_num [lam]⟩
  intro j
  ext i
  change lam i * (e j) i = lam j * (e j) i
  by_cases h : i = j
  · subst h; rfl
  · have h0 : (e j) i = 0 := by
      simp [e, EuclideanSpace.basisFun_apply, h]
    simp [h0]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.moore_penrose_pseudoinverse_eq_zero_of_mem_range_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moore_penrose_pseudoinverse_eq_zero_of_mem_range_orthogonal

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.moore_penrose_pseudoinverse_apply_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms moore_penrose_pseudoinverse_apply_map

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.spectral_formula_moore_penrose_pseudoinverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_formula_moore_penrose_pseudoinverse

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.spectral_formula_moore_penrose_pseudoinverse_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_formula_moore_penrose_pseudoinverse_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
