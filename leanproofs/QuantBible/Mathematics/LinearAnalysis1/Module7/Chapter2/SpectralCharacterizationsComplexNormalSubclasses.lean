/-
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 2
# Target: Theorem: Spectral Characterizations of Complex Normal Operator Subclasses
# Markdown Proof: [[Proof of Spectral Characterizations of Complex Normal Operator Subclasses]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7, Exercise 7.B
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`,
  `[InnerProductSpace ℂ V]`, `[FiniteDimensional ℂ V]`, and `[Nontrivial V]` for the
  single-eigenvalue characterization (matching $V \neq \{0_V\}$).
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.TheComplexSpectralTheorem

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; canonical Mathlib inner product space types, `LinearMap.adjoint`,
-- `Module.End.HasEigenvalue`, and `Submodule.orthogonalProjection` are used directly.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that if a linear operator `T` has an orthonormal basis of eigenvectors, then
its adjoint shares the same orthonormal eigenbasis with conjugated eigenvalues.
-/
private lemma adjoint_apply_of_eigenbasis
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

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
section SelfAdjointCharacterization

/--
Characterizes self-adjointness of a normal operator on a finite-dimensional complex
inner product space: `T* = T` if and only if every eigenvalue of `T` is real.
-/
theorem self_adjoint_iff_eigenvalues_real
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) :
    LinearMap.adjoint T = T ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ.im = 0 := by
  constructor
  · -- Forward implication: self-adjointness forces every eigenvalue to be real.
    intro h_sa μ h_eig
    obtain ⟨v, hv_mem, hv_ne⟩ := h_eig.exists_hasEigenvector
    have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have h_inner_eq : inner ℂ (T v) v = inner ℂ v (T v) := by
      calc
        inner ℂ (T v) v = inner ℂ v (LinearMap.adjoint T v) := by
          rw [LinearMap.adjoint_inner_right]
        _ = inner ℂ v (T v) := by rw [h_sa]
    rw [hv_eq, inner_smul_left, inner_smul_right] at h_inner_eq
    have h_self_ne : inner ℂ v v ≠ 0 := by
      intro h0
      exact hv_ne (inner_self_eq_zero.mp h0)
    have h_conj : starRingEnd ℂ μ = μ := mul_right_cancel₀ h_self_ne h_inner_eq
    have h_im := congrArg Complex.im h_conj
    simp only [Complex.conj_im] at h_im
    linarith
  · -- Converse implication: real eigenvalues force `T* = T` via the Complex Spectral Theorem.
    intro h_real
    have h_spec := complex_spectral_theorem T
    obtain ⟨e, he⟩ := h_spec.2.mp (h_spec.1.mp h_norm)
    choose μ hμ using he
    refine e.toBasis.ext fun k => ?_
    simp only [OrthonormalBasis.coe_toBasis]
    have h_ek_ne : e k ≠ 0 := by
      intro h0
      have := e.orthonormal.1 k
      simp [h0] at this
    have h_has_eig : Module.End.HasEigenvalue T (μ k) := by
      refine Module.End.hasEigenvalue_iff.mpr ?_
      intro h_bot
      have h_mem : e k ∈ Module.End.eigenspace T (μ k) :=
        Module.End.mem_eigenspace_iff.mpr (hμ k)
      rw [h_bot] at h_mem
      exact h_ek_ne h_mem
    have h_im_zero : (μ k).im = 0 := h_real (μ k) h_has_eig
    have h_conj_eq : starRingEnd ℂ (μ k) = μ k := by
      apply Complex.ext
      · simp
      · simp [h_im_zero]
    rw [adjoint_apply_of_eigenbasis T e μ hμ k, h_conj_eq, hμ k]

end SelfAdjointCharacterization

section SingleEigenvalueCharacterization

/--
Characterizes normal operators with a unique eigenvalue on a nontrivial
finite-dimensional complex inner product space: `T` has exactly one eigenvalue
if and only if `T = μ I` for some `μ ∈ ℂ`.
-/
theorem single_eigenvalue_iff_scalar_id
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    [Nontrivial V]
    (T : V →ₗ[ℂ] V)
    (h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) :
    (∃! μ : ℂ, Module.End.HasEigenvalue T μ) ↔
      ∃ μ : ℂ, T = μ • LinearMap.id := by
  constructor
  · rintro ⟨μ, _, h_uniq⟩
    have h_spec := complex_spectral_theorem T
    obtain ⟨e, he⟩ := h_spec.2.mp (h_spec.1.mp h_norm)
    choose μk hμk using he
    refine ⟨μ, e.toBasis.ext fun k => ?_⟩
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.smul_apply, LinearMap.id_apply]
    have h_ek_ne : e k ≠ 0 := by
      intro h0
      have := e.orthonormal.1 k
      simp [h0] at this
    have h_has_eig : Module.End.HasEigenvalue T (μk k) := by
      refine Module.End.hasEigenvalue_iff.mpr ?_
      intro h_bot
      have h_mem : e k ∈ Module.End.eigenspace T (μk k) :=
        Module.End.mem_eigenspace_iff.mpr (hμk k)
      rw [h_bot] at h_mem
      exact h_ek_ne h_mem
    have h_eq : μk k = μ := h_uniq (μk k) h_has_eig
    rw [hμk k, h_eq]
  · rintro ⟨μ, hT⟩
    refine ⟨μ, ?_, ?_⟩
    · obtain ⟨v, hv_ne⟩ := exists_ne (0 : V)
      refine Module.End.hasEigenvalue_iff.mpr ?_
      intro h_bot
      have h_mem : v ∈ Module.End.eigenspace T μ := by
        rw [Module.End.mem_eigenspace_iff, hT]
        simp
      rw [h_bot] at h_mem
      exact hv_ne h_mem
    · intro ν hν
      obtain ⟨w, hw_mem, hw_ne⟩ := hν.exists_hasEigenvector
      have hw_eq : T w = ν • w := Module.End.mem_eigenspace_iff.mp hw_mem
      rw [hT] at hw_eq
      simp only [LinearMap.smul_apply, LinearMap.id_apply] at hw_eq
      have h_sub : (μ - ν) • w = 0 := by
        rw [sub_smul, hw_eq, sub_self]
      have h_scalar : μ - ν = 0 := (smul_eq_zero.mp h_sub).resolve_right hw_ne
      exact (sub_eq_zero.mp h_scalar).symm

end SingleEigenvalueCharacterization

section OrthogonalProjectionCharacterization

/--
Characterizes orthogonal projections among normal operators on a finite-dimensional
complex inner product space: every eigenvalue of `T` lies in `{0, 1}` if and only if
`T` agrees with the orthogonal projection onto some subspace `U ⊆ V`.
-/
theorem eigenvalues_subset_zero_one_iff_orthogonal_projection
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) :
    (∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ = 0 ∨ μ = 1) ↔
      ∃ U : Submodule ℂ V, ∀ v : V, T v = (U.orthogonalProjectionOnto v : V) := by
  constructor
  · intro h_eig01
    -- Milestone 1: Deduce self-adjointness from reality of eigenvalues.
    have h_real : ∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ.im = 0 := by
      intro μ hμ
      rcases h_eig01 μ hμ with rfl | rfl <;> simp
    have h_sa : LinearMap.adjoint T = T :=
      (self_adjoint_iff_eigenvalues_real T h_norm).mpr h_real
    -- Milestone 2: Deduce idempotence `T² = T` on an orthonormal eigenbasis.
    have h_spec := complex_spectral_theorem T
    obtain ⟨e, he⟩ := h_spec.2.mp (h_spec.1.mp h_norm)
    choose μ hμ using he
    have h_idem : ∀ v : V, T (T v) = T v := by
      have h_eq : T ∘ₗ T = T := by
        refine e.toBasis.ext fun k => ?_
        simp only [OrthonormalBasis.coe_toBasis, LinearMap.comp_apply]
        have h_ek_ne : e k ≠ 0 := by
          intro h0
          have := e.orthonormal.1 k
          simp [h0] at this
        have h_has_eig : Module.End.HasEigenvalue T (μ k) := by
          refine Module.End.hasEigenvalue_iff.mpr ?_
          intro h_bot
          have h_mem : e k ∈ Module.End.eigenspace T (μ k) :=
            Module.End.mem_eigenspace_iff.mpr (hμ k)
          rw [h_bot] at h_mem
          exact h_ek_ne h_mem
        rw [hμ k, map_smul, hμ k, smul_smul]
        rcases h_eig01 (μ k) h_has_eig with h0 | h1
        · simp [h0]
        · simp [h1]
      intro v
      exact congrFun (congrArg DFunLike.coe h_eq) v
    -- Milestone 3: Identify `T` as the orthogonal projection onto `range T`.
    let U : Submodule ℂ V := LinearMap.range T
    refine ⟨U, fun v => ?_⟩
    have h_mem_U : T v ∈ U := ⟨v, rfl⟩
    have h_mem_orth : v - T v ∈ Uᗮ := by
      intro u hu
      obtain ⟨w, rfl⟩ := hu
      calc
        inner ℂ (T w) (v - T v) = inner ℂ w (LinearMap.adjoint T (v - T v)) := by
          rw [LinearMap.adjoint_inner_right]
        _ = inner ℂ w (T (v - T v)) := by rw [h_sa]
        _ = inner ℂ w (T v - T (T v)) := by rw [map_sub]
        _ = inner ℂ w 0 := by rw [h_idem v, sub_self]
        _ = 0 := by simp
    have h_proj_eq : U.orthogonalProjectionOnto v = ⟨T v, h_mem_U⟩ := by
      have hv_split : v = T v + (v - T v) := by abel
      calc
        U.orthogonalProjectionOnto v
            = U.orthogonalProjectionOnto (T v + (v - T v)) := congrArg _ hv_split
        _ = U.orthogonalProjectionOnto (T v) + U.orthogonalProjectionOnto (v - T v) := map_add _ _ _
        _ = ⟨T v, h_mem_U⟩ + 0 := by
          rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T v, h_mem_U⟩]
          congr 1
          exact (Submodule.orthogonalProjectionOnto_eq_zero_iff).mpr h_mem_orth
        _ = ⟨T v, h_mem_U⟩ := add_zero _
    exact congrArg Subtype.val h_proj_eq.symm
  · rintro ⟨U, hT⟩ μ hμ
    obtain ⟨v, hv_mem, hv_ne⟩ := hμ.exists_hasEigenvector
    have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have h_idem_v : T (T v) = T v := by
      rw [hT (T v), hT v]
      have h_mem : (U.orthogonalProjectionOnto v : V) ∈ U := (U.orthogonalProjectionOnto v).property
      have h_fix : U.orthogonalProjectionOnto (U.orthogonalProjectionOnto v : V) =
          ⟨(U.orthogonalProjectionOnto v : V), h_mem⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          ⟨(U.orthogonalProjectionOnto v : V), h_mem⟩
      exact congrArg Subtype.val h_fix
    have h_sq : μ ^ 2 • v = μ • v := by
      calc
        μ ^ 2 • v = μ • (μ • v) := by rw [sq, mul_smul]
        _ = μ • T v := by rw [← hv_eq]
        _ = T (μ • v) := by rw [map_smul]
        _ = T (T v) := by rw [hv_eq]
        _ = T v := h_idem_v
        _ = μ • v := hv_eq
    have h_factor : (μ * (μ - 1)) • v = 0 := by
      have : μ * (μ - 1) = μ ^ 2 - μ := by ring
      rw [this, sub_smul, h_sq, sub_self]
    have h_zero : μ * (μ - 1) = 0 := (smul_eq_zero.mp h_factor).resolve_right hv_ne
    rcases mul_eq_zero.mp h_zero with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)

end OrthogonalProjectionCharacterization

section SkewAdjointCharacterization

/--
Characterizes skew-adjointness of a normal operator on a finite-dimensional complex
inner product space: `T* = -T` if and only if every eigenvalue of `T` is purely
imaginary (`Re(μ) = 0`).
-/
theorem skew_adjoint_iff_eigenvalues_purely_imaginary
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V)
    (h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) :
    LinearMap.adjoint T = -T ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue T μ → μ.re = 0 := by
  constructor
  · -- Forward implication: skew-adjointness forces every eigenvalue to have zero real part.
    intro h_skew μ h_eig
    obtain ⟨v, hv_mem, hv_ne⟩ := h_eig.exists_hasEigenvector
    have hv_eq : T v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
    have h_inner_eq : inner ℂ (T v) v = -inner ℂ v (T v) := by
      calc
        inner ℂ (T v) v = inner ℂ v (LinearMap.adjoint T v) := by
          rw [LinearMap.adjoint_inner_right]
        _ = inner ℂ v ((-T) v) := by rw [h_skew]
        _ = -inner ℂ v (T v) := by simp
    rw [hv_eq, inner_smul_left, inner_smul_right] at h_inner_eq
    have h_self_ne : inner ℂ v v ≠ 0 := by
      intro h0
      exact hv_ne (inner_self_eq_zero.mp h0)
    have h_conj : starRingEnd ℂ μ = -μ := by
      apply mul_right_cancel₀ h_self_ne
      rw [h_inner_eq]
      ring
    have h_re := congrArg Complex.re h_conj
    simp only [Complex.conj_re, Complex.neg_re] at h_re
    linarith
  · -- Converse implication: purely imaginary eigenvalues force `T* = -T`.
    intro h_imag
    have h_spec := complex_spectral_theorem T
    obtain ⟨e, he⟩ := h_spec.2.mp (h_spec.1.mp h_norm)
    choose μ hμ using he
    refine e.toBasis.ext fun k => ?_
    simp only [OrthonormalBasis.coe_toBasis, LinearMap.neg_apply]
    have h_ek_ne : e k ≠ 0 := by
      intro h0
      have := e.orthonormal.1 k
      simp [h0] at this
    have h_has_eig : Module.End.HasEigenvalue T (μ k) := by
      refine Module.End.hasEigenvalue_iff.mpr ?_
      intro h_bot
      have h_mem : e k ∈ Module.End.eigenspace T (μ k) :=
        Module.End.mem_eigenspace_iff.mpr (hμ k)
      rw [h_bot] at h_mem
      exact h_ek_ne h_mem
    have h_re_zero : (μ k).re = 0 := h_imag (μ k) h_has_eig
    have h_conj_eq : starRingEnd ℂ (μ k) = -(μ k) := by
      apply Complex.ext
      · simp [h_re_zero]
      · simp
    rw [adjoint_apply_of_eigenbasis T e μ hμ k, h_conj_eq, neg_smul, hμ k]

end SkewAdjointCharacterization

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the normal-operator hypothesis and subclasses are jointly satisfied by
non-trivial operators on `ℂ²`: `T₁(z₁, z₂) = (z₁, 0)` (self-adjoint projection),
`T₂(z₁, z₂) = (2z₁, 2z₂)` (scalar multiple of the identity), and
`T₃(z₁, z₂) = (i z₁, -i z₂)` (skew-adjoint).
-/
lemma spectral_characterizations_witness :
    ∃ (T₁ T₂ T₃ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      T₁ ≠ 0 ∧ T₂ ≠ 0 ∧ T₃ ≠ 0 ∧
      LinearMap.adjoint T₁ ∘ₗ T₁ = T₁ ∘ₗ LinearMap.adjoint T₁ ∧
      LinearMap.adjoint T₁ = T₁ ∧
      LinearMap.adjoint T₂ ∘ₗ T₂ = T₂ ∘ₗ LinearMap.adjoint T₂ ∧
      (∃ μ : ℂ, T₂ = μ • LinearMap.id) ∧
      LinearMap.adjoint T₃ ∘ₗ T₃ = T₃ ∘ₗ LinearMap.adjoint T₃ ∧
      LinearMap.adjoint T₃ = -T₃ := by
  let T₁ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then z 0 else 0)
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  let T₂ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    (2 : ℂ) • LinearMap.id
  let T₃ : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 2 =>
        if i = 0 then Complex.I * z 0 else -(Complex.I * z 1))
      map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add, add_comm]
      map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }
  have hT₁_ne : T₁ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0)
      (congrFun (congrArg DFunLike.coe h0) (WithLp.toLp 2 ![1, 0]))
    simp [T₁] at h1
  have hT₂_ne : T₂ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0)
      (congrFun (congrArg DFunLike.coe h0) (WithLp.toLp 2 ![1, 0]))
    simp [T₂] at h1
  have hT₃_ne : T₃ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : EuclideanSpace ℂ (Fin 2) => z 0)
      (congrFun (congrArg DFunLike.coe h0) (WithLp.toLp 2 ![1, 0]))
    simp [T₃] at h1
  have hT₁_sa : LinearMap.adjoint T₁ = T₁ := by
    refine LinearMap.ext fun z => ext_inner_right ℂ fun w => ?_
    rw [LinearMap.adjoint_inner_left]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T₁]
  have hT₁_norm : LinearMap.adjoint T₁ ∘ₗ T₁ = T₁ ∘ₗ LinearMap.adjoint T₁ := by
    rw [hT₁_sa]
  have hT₂_sa : LinearMap.adjoint T₂ = T₂ := by
    refine LinearMap.ext fun z => ext_inner_right ℂ fun w => ?_
    rw [LinearMap.adjoint_inner_left]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T₂]
    ring
  have hT₂_norm : LinearMap.adjoint T₂ ∘ₗ T₂ = T₂ ∘ₗ LinearMap.adjoint T₂ := by
    rw [hT₂_sa]
  have hT₃_skew : LinearMap.adjoint T₃ = -T₃ := by
    refine LinearMap.ext fun z => ext_inner_right ℂ fun w => ?_
    rw [LinearMap.adjoint_inner_left]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T₃]
    ring
  have hT₃_norm : LinearMap.adjoint T₃ ∘ₗ T₃ = T₃ ∘ₗ LinearMap.adjoint T₃ := by
    rw [hT₃_skew]
    ext z i
    simp
  exact ⟨T₁, T₂, T₃, hT₁_ne, hT₂_ne, hT₃_ne, hT₁_norm, hT₁_sa, hT₂_norm, ⟨2, rfl⟩,
    hT₃_norm, hT₃_skew⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.self_adjoint_iff_eigenvalues_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_iff_eigenvalues_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.single_eigenvalue_iff_scalar_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_eigenvalue_iff_scalar_id

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.eigenvalues_subset_zero_one_iff_orthogonal_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalues_subset_zero_one_iff_orthogonal_projection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.skew_adjoint_iff_eigenvalues_purely_imaginary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms skew_adjoint_iff_eigenvalues_purely_imaginary

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.spectral_characterizations_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_characterizations_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
