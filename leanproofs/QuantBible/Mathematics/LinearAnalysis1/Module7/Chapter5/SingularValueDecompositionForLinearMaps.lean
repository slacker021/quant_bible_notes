-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 5 (Singular Value Decomposition)
# Target: Theorem: Singular Value Decomposition for Linear Maps
# Markdown Proof: [[Proof of Singular Value Decomposition for Linear Maps.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 7.72
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `𝕜` satisfying `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`).
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]`, `[NormedAddCommGroup W]`, `[InnerProductSpace 𝕜 W]`,
  `[FiniteDimensional 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

open scoped ComplexConjugate

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes that the Gram operator `T* ∘ T` is symmetric with respect to the inner product on `V`.
-/
private lemma gram_isSymmetric
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) :
    (LinearMap.adjoint T ∘ₗ T).IsSymmetric := by
  intro x y
  calc
    inner 𝕜 ((LinearMap.adjoint T ∘ₗ T) x) y
      = inner 𝕜 (LinearMap.adjoint T (T x)) y := rfl
    _ = inner 𝕜 (T x) (T y) := LinearMap.adjoint_inner_left T y (T x)
    _ = inner 𝕜 x (LinearMap.adjoint T (T y)) := (LinearMap.adjoint_inner_right T x (T y)).symm
    _ = inner 𝕜 x ((LinearMap.adjoint T ∘ₗ T) y) := rfl

/--
Shows that every real eigenvalue of the Gram operator `T* ∘ T` is nonnegative.
-/
private lemma gram_eigenvalue_nonneg
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (v : V) (hv : ‖v‖ = 1)
    (μ : ℝ)
    (h_eig : (LinearMap.adjoint T ∘ₗ T) v = (μ : 𝕜) • v) :
    0 ≤ μ := by
  have h_re : RCLike.re (inner 𝕜 (T v) (T v)) = μ := by
    calc
      RCLike.re (inner 𝕜 (T v) (T v))
        = RCLike.re (inner 𝕜 v ((LinearMap.adjoint T ∘ₗ T) v)) := by
            rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      _ = RCLike.re (inner 𝕜 v ((μ : 𝕜) • v)) := by rw [h_eig]
      _ = RCLike.re ((μ : 𝕜) * inner 𝕜 v v) := by rw [inner_smul_right]
      _ = RCLike.re ((μ : 𝕜) * ((‖v‖ : 𝕜) ^ 2)) := by rw [inner_self_eq_norm_sq_to_K]
      _ = RCLike.re (μ : 𝕜) := by simp [hv]
      _ = μ := RCLike.ofReal_re μ
  have h_nonneg : 0 ≤ RCLike.re (inner 𝕜 (T v) (T v)) := by
    rw [inner_self_eq_norm_sq]
    positivity
  linarith

/--
Shows that `T` annihilates any unit eigenvector of `T* ∘ T` with eigenvalue `0`.
-/
private lemma map_eq_zero_of_gram_eigenvalue_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (v : V)
    (h_eig : (LinearMap.adjoint T ∘ₗ T) v = 0) :
    T v = 0 := by
  have h_sq : ‖T v‖ ^ 2 = 0 := by
    calc
      ‖T v‖ ^ 2 = RCLike.re (inner 𝕜 (T v) (T v)) := (inner_self_eq_norm_sq (T v)).symm
      _ = RCLike.re (inner 𝕜 v ((LinearMap.adjoint T ∘ₗ T) v)) := by
            rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      _ = RCLike.re (inner 𝕜 v 0) := by rw [h_eig]
      _ = 0 := by simp
  have h_norm : ‖T v‖ = 0 := by nlinarith [norm_nonneg (T v)]
  exact norm_eq_zero.mp h_norm

-- Zone 5: Primary Target Theorem

/--
Establishes the Singular Value Decomposition for a linear map `T : V →ₗ[𝕜] W`
between finite-dimensional inner product spaces over `𝕜` (`ℝ` or `ℂ`):
there exist `m ≤ finrank 𝕜 V`, strictly positive real singular values `s : Fin m → ℝ`,
and orthonormal families `e : Fin m → V` and `f : Fin m → W` such that
`T v = ∑ k : Fin m, (s k : 𝕜) • (inner 𝕜 (e k) v • f k)` for all `v : V`.
-/
theorem singular_value_decomposition
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) :
    ∃ (m : ℕ) (s : Fin m → ℝ) (e : Fin m → V) (f : Fin m → W),
      m ≤ Module.finrank 𝕜 V ∧
      (∀ k : Fin m, 0 < s k) ∧
      Orthonormal 𝕜 e ∧
      Orthonormal 𝕜 f ∧
      ∀ v : V, T v = ∑ k : Fin m, (s k : 𝕜) • (inner 𝕜 (e k) v • f k) := by
  classical
  -- Milestone 1: Apply the spectral theorem to the symmetric Gram operator `G = T* ∘ T`.
  let G : V →ₗ[𝕜] V := LinearMap.adjoint T ∘ₗ T
  have hG_symm : G.IsSymmetric := gram_isSymmetric T
  let n : ℕ := Module.finrank 𝕜 V
  let b : OrthonormalBasis (Fin n) 𝕜 V := hG_symm.eigenvectorBasis rfl
  let μ : Fin n → ℝ := hG_symm.eigenvalues rfl
  have h_eig : ∀ i : Fin n, G (b i) = (μ i : 𝕜) • b i := fun i =>
    hG_symm.apply_eigenvectorBasis rfl i
  have h_nonneg : ∀ i : Fin n, 0 ≤ μ i := fun i =>
    gram_eigenvalue_nonneg T (b i) (b.orthonormal.1 i) (μ i) (h_eig i)
  -- Milestone 2: Index the strictly positive eigenvalues.
  let P := { i : Fin n // 0 < μ i }
  let m : ℕ := Fintype.card P
  let φ : Fin m ≃ P := (Fintype.equivFin P).symm
  have hm_le : m ≤ n := by
    simpa [m, P] using Fintype.card_subtype_le (fun i : Fin n => 0 < μ i)
  -- Milestone 3: Define singular values, right singular vectors, and left singular vectors.
  let s : Fin m → ℝ := fun k => Real.sqrt (μ (φ k).val)
  let e : Fin m → V := fun k => b (φ k).val
  let f : Fin m → W := fun k => ((s k)⁻¹ : 𝕜) • T (e k)
  have hs_pos : ∀ k : Fin m, 0 < s k := fun k => Real.sqrt_pos.mpr (φ k).property
  have hs_sq : ∀ k : Fin m, s k ^ 2 = μ (φ k).val := fun k =>
    Real.sq_sqrt (le_of_lt (φ k).property)
  have he_ortho : Orthonormal 𝕜 e := by
    have hinj : Function.Injective (fun k : Fin m => (φ k).val) :=
      Subtype.val_injective.comp φ.injective
    exact b.orthonormal.comp (fun k => (φ k).val) hinj
  -- Milestone 4: Prove orthonormality of `(f_1, ..., f_m)`.
  have hf_ortho : Orthonormal 𝕜 f := by
    rw [orthonormal_iff_ite]
    intro j k
    have hsj_ne : (s j : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt (hs_pos j)
    have hsk_ne : (s k : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt (hs_pos k)
    have h_inner_eq :
        inner 𝕜 (f j) (f k) =
          ((s j : 𝕜)⁻¹ * (s k : 𝕜)⁻¹ * (μ (φ k).val : 𝕜)) * inner 𝕜 (e j) (e k) := by
      calc
        inner 𝕜 (f j) (f k)
          = inner 𝕜 (((s j)⁻¹ : 𝕜) • T (e j)) (((s k)⁻¹ : 𝕜) • T (e k)) := rfl
        _ = conj ((s j)⁻¹ : 𝕜) * (((s k)⁻¹ : 𝕜) * inner 𝕜 (T (e j)) (T (e k))) := by
              rw [inner_smul_left, inner_smul_right]
        _ = ((s j)⁻¹ : 𝕜) * ((s k)⁻¹ : 𝕜) * inner 𝕜 (e j) (G (e k)) := by
              rw [RCLike.conj_inv, RCLike.conj_ofReal]
              change _ = ((s j)⁻¹ : 𝕜) * ((s k)⁻¹ : 𝕜) *
                inner 𝕜 (e j) (LinearMap.adjoint T (T (e k)))
              rw [LinearMap.adjoint_inner_right]
              ring
        _ = ((s j)⁻¹ : 𝕜) * ((s k)⁻¹ : 𝕜) * inner 𝕜 (e j) ((μ (φ k).val : 𝕜) • e k) := by
              rw [h_eig (φ k).val]
        _ = ((s j)⁻¹ : 𝕜) * ((s k)⁻¹ : 𝕜) * (μ (φ k).val : 𝕜) * inner 𝕜 (e j) (e k) := by
              rw [inner_smul_right]
              ring
    rw [h_inner_eq, orthonormal_iff_ite.mp he_ortho j k]
    by_cases hjk : j = k
    · subst hjk
      have h_mu_eq : (μ (φ j).val : 𝕜) = (s j : 𝕜) ^ 2 := by
        exact_mod_cast (hs_sq j).symm
      rw [ite_eq_left rfl, h_mu_eq]
      field_simp [hsj_ne]
    · simp [hjk]
  -- Milestone 5: Show `T (b i) = 0` for non-positive (hence zero) eigenvalues.
  have h_vanish : ∀ i : Fin n, ¬ (0 < μ i) → T (b i) = 0 := by
    intro i hi
    have h_zero : μ i = 0 := le_antisymm (not_lt.mp hi) (h_nonneg i)
    have hG_zero : G (b i) = 0 := by simp [h_eig i, h_zero]
    exact map_eq_zero_of_gram_eigenvalue_zero T (b i) hG_zero
  -- Milestone 6: Assemble the SVD expansion via Fourier expansion in `b`.
  refine ⟨m, s, e, f, hm_le, hs_pos, he_ortho, hf_ortho, ?_⟩
  intro v
  have h_fourier : v = ∑ i : Fin n, inner 𝕜 (b i) v • b i := (b.sum_repr' v).symm
  calc
    T v = T (∑ i : Fin n, inner 𝕜 (b i) v • b i) := by rw [← h_fourier]
    _ = ∑ i : Fin n, inner 𝕜 (b i) v • T (b i) := by simp [map_sum, map_smul]
    _ = ∑ i : Fin n with 0 < μ i, inner 𝕜 (b i) v • T (b i) := by
          symm
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i _ hi
          have h_not_pos : ¬ (0 < μ i) := by
            simpa [Finset.mem_filter] using hi
          simp [h_vanish i h_not_pos]
    _ = ∑ p : P, inner 𝕜 (b p.val) v • T (b p.val) := by
          exact Finset.sum_subtype (Finset.univ.filter (fun i : Fin n => 0 < μ i))
            (p := fun i : Fin n => 0 < μ i) (fun _ => by simp)
            (fun i => inner 𝕜 (b i) v • T (b i))
    _ = ∑ k : Fin m, inner 𝕜 (e k) v • T (e k) := by
          exact (Fintype.sum_equiv φ
            (fun k => inner 𝕜 (e k) v • T (e k))
            (fun p => inner 𝕜 (b p.val) v • T (b p.val))
            (fun _ => rfl)).symm
    _ = ∑ k : Fin m, (s k : 𝕜) • (inner 𝕜 (e k) v • f k) := by
          apply Finset.sum_congr rfl
          intro k _
          have hsk_ne : (s k : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt (hs_pos k)
          dsimp [f]
          rw [smul_comm (s k : 𝕜), smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hsk_ne, mul_one]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `singular_value_decomposition` are jointly
satisfiable by a nonzero linear map on a nontrivial finite-dimensional Euclidean
space, with `T ≠ 0` and positive singular value count `m ≥ 1`.
-/
lemma singular_value_decomposition_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      ∃ (m : ℕ) (s : Fin m → ℝ)
        (e : Fin m → EuclideanSpace ℝ (Fin 2))
        (f : Fin m → EuclideanSpace ℝ (Fin 2)),
        1 ≤ m ∧
        m ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
        (∀ k : Fin m, 0 < s k) ∧
        Orthonormal ℝ e ∧
        Orthonormal ℝ f ∧
        ∀ v, T v = ∑ k : Fin m, s k • (inner ℝ (e k) v • f k) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
  have hT_ne : T ≠ 0 := by
    intro h
    have h1 : T (EuclideanSpace.single 0 (1 : ℝ)) = 0 := by simp [h]
    have h2 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      simp [EuclideanSpace.single]
    have h3 : (1 : ℝ) = 0 := by
      calc
        (1 : ℝ) = ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ := h2.symm
        _ = ‖T (EuclideanSpace.single 0 (1 : ℝ))‖ := rfl
        _ = ‖(0 : EuclideanSpace ℝ (Fin 2))‖ := by rw [h1]
        _ = 0 := norm_zero
    norm_num at h3
  obtain ⟨m, s, e, f, hm_le, hs_pos, he, hf, h_svd⟩ := singular_value_decomposition T
  have hm_ge : 1 ≤ m := by
    by_contra hm_lt
    have hm_zero : m = 0 := by omega
    subst hm_zero
    have h0 : T = 0 := LinearMap.ext fun v => by
      simpa using h_svd v
    exact hT_ne h0
  exact ⟨T, hT_ne, m, s, e, f, hm_ge, hm_le, hs_pos, he, hf, h_svd⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.singular_value_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singular_value_decomposition

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.singular_value_decomposition_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singular_value_decomposition_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
