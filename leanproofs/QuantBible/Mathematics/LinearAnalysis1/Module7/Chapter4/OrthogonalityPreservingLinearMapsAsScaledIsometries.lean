-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Volume: Linear Analysis 1 - Module 7 - Operators on Inner Product Spaces
# Chapter: Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization
# Target: Theorem: Orthogonality-Preserving Linear Maps as Scaled Isometries
# Markdown Proof: [[Proof of Orthogonality-Preserving Linear Maps as Scaled Isometries]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Chapter 7 (Isometries)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` models the scalar field
  `ℝ` or `ℂ`, and `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]` (and the analogous instances on `W`) model finite-dimensional
  inner product spaces over `𝕜`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

open scoped InnerProductSpace BigOperators

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that for any two distinct vectors in an orthonormal basis, the sum and
difference are orthogonal.
-/
private lemma inner_add_sub_eq_zero_of_orthonormal
    {𝕜 V ι : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [Fintype ι]
    (e : OrthonormalBasis ι 𝕜 V) {j k : ι} (hjk : j ≠ k) :
    ⟪e j + e k, e j - e k⟫_𝕜 = 0 := by
  rw [inner_add_left, inner_sub_right, inner_sub_right]
  have hjj : ⟪e j, e j⟫_𝕜 = (1 : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]
    norm_num
  have hkk : ⟪e k, e k⟫_𝕜 = (1 : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]
    norm_num
  have hjk' : ⟪e j, e k⟫_𝕜 = 0 := e.orthonormal.2 hjk
  have hkj' : ⟪e k, e j⟫_𝕜 = 0 := e.orthonormal.2 hjk.symm
  rw [hjj, hkk, hjk', hkj']
  ring

/--
Shows that an orthogonality-preserving linear map sends distinct orthonormal
basis vectors to vectors of equal norm.
-/
private lemma norm_map_eq_of_orthogonality_preserving
    {𝕜 V W ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [Fintype ι]
    (T : V →ₗ[𝕜] W)
    (h_orth : ∀ u v : V, ⟪u, v⟫_𝕜 = 0 → ⟪T u, T v⟫_𝕜 = 0)
    (e : OrthonormalBasis ι 𝕜 V) {j k : ι} (hjk : j ≠ k) :
    ‖T (e j)‖ = ‖T (e k)‖ := by
  have h_sum_diff : ⟪e j + e k, e j - e k⟫_𝕜 = 0 :=
    inner_add_sub_eq_zero_of_orthonormal e hjk
  have h_map_sum_diff : ⟪T (e j + e k), T (e j - e k)⟫_𝕜 = 0 :=
    h_orth (e j + e k) (e j - e k) h_sum_diff
  have h_map_jk : ⟪T (e j), T (e k)⟫_𝕜 = 0 := h_orth (e j) (e k) (e.orthonormal.2 hjk)
  have h_map_kj : ⟪T (e k), T (e j)⟫_𝕜 = 0 := h_orth (e k) (e j) (e.orthonormal.2 hjk.symm)
  have h_sq_eq : ((‖T (e j)‖ : 𝕜) ^ 2) = ((‖T (e k)‖ : 𝕜) ^ 2) := by
    have h_exp : ⟪T (e j), T (e j)⟫_𝕜 + ⟪T (e k), T (e j)⟫_𝕜 -
        (⟪T (e j), T (e k)⟫_𝕜 + ⟪T (e k), T (e k)⟫_𝕜) = 0 := by
      simpa only [map_add, map_sub, inner_add_left, inner_sub_right] using h_map_sum_diff
    rw [h_map_jk, h_map_kj, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h_exp
    linear_combination h_exp
  have h_sq_real : ‖T (e j)‖ ^ 2 = ‖T (e k)‖ ^ 2 := by
    have := congrArg RCLike.re h_sq_eq
    simpa [RCLike.ofReal_pow] using this
  nlinarith [norm_nonneg (T (e j)), norm_nonneg (T (e k))]

-- Zone 5: Primary Target Theorems
/--
Establishes sufficiency: every scalar multiple of a linear isometry preserves
orthogonality.
-/
theorem scalar_multiple_of_isometry_preserves_orthogonality
    {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (c : 𝕜)
    (S : V →ₗᵢ[𝕜] W)
    (h_eq : ∀ v : V, T v = c • S v) :
    ∀ u v : V, ⟪u, v⟫_𝕜 = 0 → ⟪T u, T v⟫_𝕜 = 0 := by
  intro u v huv
  calc
    ⟪T u, T v⟫_𝕜 = ⟪c • S u, c • S v⟫_𝕜 := by rw [h_eq u, h_eq v]
    _ = starRingEnd 𝕜 c * (c * ⟪S u, S v⟫_𝕜) := by
          rw [inner_smul_left, inner_smul_right]
    _ = starRingEnd 𝕜 c * (c * ⟪u, v⟫_𝕜) := by rw [S.inner_map_map u v]
    _ = 0 := by rw [huv]; ring

/--
Establishes necessity for nonzero maps: every nonzero orthogonality-preserving
linear map between finite-dimensional inner product spaces is a positive real
scalar multiple of a linear isometry.
-/
theorem orthogonality_preserving_nonzero_is_scaled_isometry
    {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (T : V →ₗ[𝕜] W)
    (h_orth : ∀ u v : V, ⟪u, v⟫_𝕜 = 0 → ⟪T u, T v⟫_𝕜 = 0)
    (h_ne : T ≠ 0) :
    ∃ (c : ℝ) (S : V →ₗᵢ[𝕜] W), 0 < c ∧ ∀ v : V, T v = (c : 𝕜) • S v := by
  let n : ℕ := Module.finrank 𝕜 V
  let e : OrthonormalBasis (Fin n) 𝕜 V := stdOrthonormalBasis 𝕜 V
  have hn : 0 < n := by
    by_contra h_not_pos
    have h_zero : n = 0 := Nat.eq_zero_of_not_pos h_not_pos
    apply h_ne
    ext v
    have h_sub : Subsingleton V := Module.finrank_zero_iff.mp h_zero
    simp [Subsingleton.elim v 0]
  let i₀ : Fin n := ⟨0, hn⟩
  let c : ℝ := ‖T (e i₀)‖
  have h_norm_const : ∀ k : Fin n, ‖T (e k)‖ = c := by
    intro k
    by_cases hk : k = i₀
    · rw [hk]
    · exact norm_map_eq_of_orthogonality_preserving T h_orth e hk
  have hc_pos : 0 < c := by
    by_contra h_not_pos
    have hc_zero : c = 0 := le_antisymm (le_of_not_gt h_not_pos) (norm_nonneg _)
    apply h_ne
    ext v
    have hv : v = ∑ i : Fin n, ⟪e i, v⟫_𝕜 • e i := (e.sum_repr' v).symm
    rw [hv, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have h_Tei : T (e i) = 0 := by
      apply norm_eq_zero.mp
      rw [h_norm_const i, hc_zero]
    simp [h_Tei]
  have hc_ne : (c : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
  let S_lin : V →ₗ[𝕜] W := ((c : 𝕜)⁻¹) • T
  have h_S_orthonormal : Orthonormal 𝕜 (fun i : Fin n => S_lin (e i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, inner_self_eq_norm_sq_to_K, S_lin, LinearMap.smul_apply,
        norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hc_pos, h_norm_const i]
      rw [inv_mul_cancel₀ (ne_of_gt hc_pos)]
      norm_num
    · simp only [hij, ↓reduceIte, S_lin, LinearMap.smul_apply, inner_smul_left, inner_smul_right]
      rw [h_orth (e i) (e j) (e.orthonormal.2 hij)]
      ring
  have h_S_norm : ∀ v : V, ‖S_lin v‖ = ‖v‖ := by
    intro v
    have hv : v = ∑ i : Fin n, ⟪e i, v⟫_𝕜 • e i := (e.sum_repr' v).symm
    have h_inner_eq : ⟪S_lin v, S_lin v⟫_𝕜 = ⟪v, v⟫_𝕜 := by
      conv_lhs => rw [hv, map_sum]
      conv_rhs => rw [hv]
      rw [sum_inner, sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [inner_sum, inner_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [map_smul, inner_smul_left, inner_smul_right]
      by_cases hij : i = j
      · subst hij
        have h1 : ⟪S_lin (e i), S_lin (e i)⟫_𝕜 = 1 := by
          rw [inner_self_eq_norm_sq_to_K, h_S_orthonormal.1 i]; norm_num
        have h2 : ⟪e i, e i⟫_𝕜 = 1 := by
          rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]; norm_num
        rw [h1, h2]
      · rw [h_S_orthonormal.2 hij, e.orthonormal.2 hij]
    have h_sq_eq : ‖S_lin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h_inner_eq
      have := congrArg RCLike.re h_inner_eq
      simpa [RCLike.ofReal_pow] using this
    nlinarith [norm_nonneg (S_lin v), norm_nonneg v]
  let S : V →ₗᵢ[𝕜] W := { toLinearMap := S_lin, norm_map' := h_S_norm }
  refine ⟨c, S, hc_pos, ?_⟩
  intro v
  simp only [S, S_lin, LinearIsometry.coe_mk, LinearMap.smul_apply, smul_smul]
  rw [mul_inv_cancel₀ hc_ne, one_smul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `orthogonality_preserving_nonzero_is_scaled_isometry`
are jointly satisfiable on `EuclideanSpace ℝ (Fin 2)` by the nonzero scaled
reflection `T(x₀, x₁) = (3x₀, -3x₁)`.
-/
lemma orthogonality_preserving_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      (∀ u v : EuclideanSpace ℝ (Fin 2), ⟪u, v⟫_ℝ = 0 → ⟪T u, T v⟫_ℝ = 0) ∧
      T ≠ 0 := by
  let S_lin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => if i = 0 then x 0 else -x 1)
      map_add' := by
        intro x y; ext i; fin_cases i <;> simp [add_comm]
      map_smul' := by
        intro r x; ext i; fin_cases i <;> simp }
  let S : EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toLinearMap := S_lin
      norm_map' := by
        intro x
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp [S_lin, Fin.sum_univ_two] }
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := (3 : ℝ) • S.toLinearMap
  refine ⟨T, ?_, ?_⟩
  · exact scalar_multiple_of_isometry_preserves_orthogonality T 3 S (fun _ => rfl)
  · intro h_zero
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have h0 : T e0 0 = 0 := by simp [h_zero]
    have h3 : T e0 0 = 3 := by simp [T, S, S_lin, e0]
    linarith

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.scalar_multiple_of_isometry_preserves_orthogonality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalar_multiple_of_isometry_preserves_orthogonality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.orthogonality_preserving_nonzero_is_scaled_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthogonality_preserving_nonzero_is_scaled_isometry

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.orthogonality_preserving_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms orthogonality_preserving_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
