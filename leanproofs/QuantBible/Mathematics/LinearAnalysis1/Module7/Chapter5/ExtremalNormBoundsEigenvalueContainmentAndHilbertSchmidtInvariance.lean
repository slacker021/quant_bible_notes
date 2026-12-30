-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 5 (Singular Value Decomposition)
# Target: Theorem: Extremal Norm Bounds, Eigenvalue Containment, and Hilbert-Schmidt Invariance
# Markdown Proof:
  [[Proof of Extremal Norm Bounds, Eigenvalue Containment, and Hilbert-Schmidt Invariance]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7E
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, `[NormedAddCommGroup W]`,
  `[InnerProductSpace 𝕜 W]`, `[FiniteDimensional 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

open scoped BigOperators InnerProductSpace

section HilbertSchmidtAndExtremalBounds

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expresses the squared norm of a vector mapped by a linear operator as the sum of
squared inner product norms with an orthonormal basis of the codomain, via Parseval's identity.
-/
private lemma parseval_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    {m : ℕ} (b : OrthonormalBasis (Fin m) 𝕜 E) (x : E) :
    ‖x‖ ^ 2 = ∑ j : Fin m, ‖⟪b j, x⟫_𝕜‖ ^ 2 := by
  exact (b.sum_sq_norm_inner_right x).symm

/--
Computes the squared norm of `T (e k)` when `e k` is a unit eigenvector of `T* T`
with eigenvalue `(s k)^2`.
-/
private lemma norm_sq_apply_of_adjoint_eigenvector
    (T : V →ₗ[𝕜] W)
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (s : Fin n → ℝ)
    (k : Fin n)
    (h_eig : LinearMap.adjoint T (T (e k)) = ((s k : 𝕜) ^ 2) • e k) :
    ‖T (e k)‖ ^ 2 = s k ^ 2 := by
  have h_inner : ⟪T (e k), T (e k)⟫_𝕜 = ((s k : 𝕜) ^ 2) := by
    calc
      ⟪T (e k), T (e k)⟫_𝕜 = ⟪LinearMap.adjoint T (T (e k)), e k⟫_𝕜 := by
        rw [LinearMap.adjoint_inner_left]
      _ = ⟪((s k : 𝕜) ^ 2) • e k, e k⟫_𝕜 := by
        rw [h_eig]
      _ = starRingEnd 𝕜 ((s k : 𝕜) ^ 2) * ⟪e k, e k⟫_𝕜 := by
        rw [inner_smul_left]
      _ = ((s k : 𝕜) ^ 2) * 1 := by
        have h_conj : starRingEnd 𝕜 ((s k : 𝕜) ^ 2) = (s k : 𝕜) ^ 2 := by
          simp
        rw [h_conj, inner_self_eq_norm_sq_to_K, e.orthonormal.1 k]
        simp
      _ = (s k : 𝕜) ^ 2 := by ring
  have h_re := congrArg RCLike.re h_inner
  rw [inner_self_eq_norm_sq_to_K] at h_re
  simpa using h_re

-- Zone 5: Primary Target Theorems
/--
Establishes that the Hilbert-Schmidt sum of a linear map `T` over any orthonormal basis
of `V` equals the Hilbert-Schmidt sum of its adjoint `T*` over any orthonormal basis of `W`.
-/
theorem hilbert_schmidt_adjoint_invariance
    (T : V →ₗ[𝕜] W)
    {n M : ℕ}
    (v : OrthonormalBasis (Fin n) 𝕜 V)
    (w : OrthonormalBasis (Fin M) 𝕜 W) :
    ∑ k : Fin n, ‖T (v k)‖ ^ 2 = ∑ j : Fin M, ‖LinearMap.adjoint T (w j)‖ ^ 2 := by
  calc
    ∑ k : Fin n, ‖T (v k)‖ ^ 2
        = ∑ k : Fin n, ∑ j : Fin M, ‖⟪w j, T (v k)⟫_𝕜‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro k _
          exact parseval_norm_sq w (T (v k))
    _ = ∑ j : Fin M, ∑ k : Fin n, ‖⟪w j, T (v k)⟫_𝕜‖ ^ 2 := by
          exact Finset.sum_comm
    _ = ∑ j : Fin M, ∑ k : Fin n, ‖⟪v k, LinearMap.adjoint T (w j)⟫_𝕜‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro k _
          have h_adj : ⟪w j, T (v k)⟫_𝕜 = ⟪LinearMap.adjoint T (w j), v k⟫_𝕜 := by
            rw [LinearMap.adjoint_inner_left]
          rw [h_adj, norm_inner_symm]
    _ = ∑ j : Fin M, ‖LinearMap.adjoint T (w j)‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j _
          exact (parseval_norm_sq v (LinearMap.adjoint T (w j))).symm

/--
Establishes that the Hilbert-Schmidt sums of `T` and `T*` over arbitrary orthonormal bases
both equal the sum of the squared singular values.
-/
theorem hilbert_schmidt_eq_sum_sq_singular_values
    (T : V →ₗ[𝕜] W)
    {n M : ℕ}
    (v e : OrthonormalBasis (Fin n) 𝕜 V)
    (w : OrthonormalBasis (Fin M) 𝕜 W)
    (s : Fin n → ℝ)
    (h_eig : ∀ k : Fin n, LinearMap.adjoint T (T (e k)) = ((s k : 𝕜) ^ 2) • e k) :
    (∑ k : Fin n, ‖T (v k)‖ ^ 2 = ∑ k : Fin n, s k ^ 2) ∧
    (∑ j : Fin M, ‖LinearMap.adjoint T (w j)‖ ^ 2 = ∑ k : Fin n, s k ^ 2) := by
  have h_e : ∑ k : Fin n, ‖T (e k)‖ ^ 2 = ∑ k : Fin n, s k ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    exact norm_sq_apply_of_adjoint_eigenvector T e s k (h_eig k)
  have h_adj_e : ∑ j : Fin M, ‖LinearMap.adjoint T (w j)‖ ^ 2 = ∑ k : Fin n, ‖T (e k)‖ ^ 2 :=
    (hilbert_schmidt_adjoint_invariance T e w).symm
  have h_adj_v : ∑ k : Fin n, ‖T (v k)‖ ^ 2 = ∑ j : Fin M, ‖LinearMap.adjoint T (w j)‖ ^ 2 :=
    hilbert_schmidt_adjoint_invariance T v w
  refine ⟨?_, ?_⟩
  · calc
      ∑ k : Fin n, ‖T (v k)‖ ^ 2
          = ∑ j : Fin M, ‖LinearMap.adjoint T (w j)‖ ^ 2 := h_adj_v
      _ = ∑ k : Fin n, ‖T (e k)‖ ^ 2 := h_adj_e
      _ = ∑ k : Fin n, s k ^ 2 := h_e
  · calc
      ∑ j : Fin M, ‖LinearMap.adjoint T (w j)‖ ^ 2
          = ∑ k : Fin n, ‖T (e k)‖ ^ 2 := h_adj_e
      _ = ∑ k : Fin n, s k ^ 2 := h_e

/--
Establishes the extremal norm bounds `s_min * ‖x‖ ≤ ‖T x‖ ≤ s_max * ‖x‖` for every `x ∈ V`
from an orthonormal eigenbasis of `T* T` with singular values bounded between `s_min` and `s_max`.
-/
theorem extremal_norm_bounds
    (T : V →ₗ[𝕜] W)
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (s : Fin n → ℝ)
    (s_min s_max : ℝ)
    (h_s_nonneg : ∀ k : Fin n, 0 ≤ s k)
    (h_s_min_nonneg : 0 ≤ s_min)
    (h_s_max_nonneg : 0 ≤ s_max)
    (h_bounds : ∀ k : Fin n, s_min ≤ s k ∧ s k ≤ s_max)
    (h_eig : ∀ k : Fin n, LinearMap.adjoint T (T (e k)) = ((s k : 𝕜) ^ 2) • e k)
    (x : V) :
    s_min * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ s_max * ‖x‖ := by
  have h_decomp : x = ∑ k : Fin n, ⟪e k, x⟫_𝕜 • e k := (e.sum_repr' x).symm
  have h_Tx_sq : ‖T x‖ ^ 2 = ∑ k : Fin n, s k ^ 2 * ‖⟪e k, x⟫_𝕜‖ ^ 2 := by
    have h_inner_eq : ⟪T x, T x⟫_𝕜 = ∑ k : Fin n, ((s k : 𝕜) ^ 2) * ⟪⟪e k, x⟫_𝕜 • e k, x⟫_𝕜 := by
      calc
        ⟪T x, T x⟫_𝕜 = ⟪LinearMap.adjoint T (T x), x⟫_𝕜 := by
          rw [LinearMap.adjoint_inner_left]
        _ = ⟪LinearMap.adjoint T (T (∑ k : Fin n, ⟪e k, x⟫_𝕜 • e k)), x⟫_𝕜 := by
          conv_lhs => rw [h_decomp]
          rw [← h_decomp]
        _ = ⟪∑ k : Fin n, ⟪e k, x⟫_𝕜 • LinearMap.adjoint T (T (e k)), x⟫_𝕜 := by
          simp only [map_sum, map_smul]
        _ = ∑ k : Fin n, ⟪⟪e k, x⟫_𝕜 • (((s k : 𝕜) ^ 2) • e k), x⟫_𝕜 := by
          rw [sum_inner]
          apply Finset.sum_congr rfl
          intro k _
          rw [h_eig k]
        _ = ∑ k : Fin n, ((s k : 𝕜) ^ 2) * ⟪⟪e k, x⟫_𝕜 • e k, x⟫_𝕜 := by
          apply Finset.sum_congr rfl
          intro k _
          rw [smul_smul, mul_comm, ← smul_smul, inner_smul_left]
          simp
    have h_re := congrArg RCLike.re h_inner_eq
    rw [inner_self_eq_norm_sq_to_K] at h_re
    have h_lhs : RCLike.re ((‖T x‖ : 𝕜) ^ 2) = ‖T x‖ ^ 2 := by simp
    rw [h_lhs] at h_re
    rw [h_re, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h_term : ⟪⟪e k, x⟫_𝕜 • e k, x⟫_𝕜 = (‖⟪e k, x⟫_𝕜‖ : 𝕜) ^ 2 := by
      rw [inner_smul_left, RCLike.conj_mul]
    rw [h_term]
    simp
  have h_x_sq : ‖x‖ ^ 2 = ∑ k : Fin n, ‖⟪e k, x⟫_𝕜‖ ^ 2 := parseval_norm_sq e x
  have h_sq_lower : (s_min * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 := by
    rw [mul_pow, h_x_sq, Finset.mul_sum, h_Tx_sq]
    apply Finset.sum_le_sum
    intro k _
    have hs : s_min ^ 2 ≤ s k ^ 2 := by
      nlinarith [(h_bounds k).1, h_s_min_nonneg, h_s_nonneg k]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  have h_sq_upper : ‖T x‖ ^ 2 ≤ (s_max * ‖x‖) ^ 2 := by
    rw [mul_pow, h_x_sq, Finset.mul_sum, h_Tx_sq]
    apply Finset.sum_le_sum
    intro k _
    have hs : s k ^ 2 ≤ s_max ^ 2 := by
      nlinarith [(h_bounds k).2, h_s_max_nonneg, h_s_nonneg k]
    exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg h_s_min_nonneg (norm_nonneg x), norm_nonneg (T x)]
  · nlinarith [mul_nonneg h_s_max_nonneg (norm_nonneg x), norm_nonneg (T x)]

/--
Establishes eigenvalue containment `s_min ≤ ‖μ‖ ≤ s_max` for any eigenvalue `μ`
of an endomorphism `T : V →ₗ[𝕜] V`.
-/
theorem eigenvalue_containment
    (T : V →ₗ[𝕜] V)
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (s : Fin n → ℝ)
    (s_min s_max : ℝ)
    (h_s_nonneg : ∀ k : Fin n, 0 ≤ s k)
    (h_s_min_nonneg : 0 ≤ s_min)
    (h_s_max_nonneg : 0 ≤ s_max)
    (h_bounds : ∀ k : Fin n, s_min ≤ s k ∧ s k ≤ s_max)
    (h_eig : ∀ k : Fin n, LinearMap.adjoint T (T (e k)) = ((s k : 𝕜) ^ 2) • e k)
    (μ : 𝕜)
    (x : V)
    (h_nonzero : x ≠ 0)
    (h_eigvec : T x = μ • x) :
    s_min ≤ ‖μ‖ ∧ ‖μ‖ ≤ s_max := by
  have h_norm_pos : 0 < ‖x‖ := norm_pos_iff.mpr h_nonzero
  have h_ext :=
    extremal_norm_bounds T e s s_min s_max h_s_nonneg h_s_min_nonneg h_s_max_nonneg h_bounds h_eig x
  rw [h_eigvec, norm_smul] at h_ext
  refine ⟨?_, ?_⟩
  · exact le_of_mul_le_mul_right h_ext.1 h_norm_pos
  · exact le_of_mul_le_mul_right h_ext.2 h_norm_pos

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of the extremal norm bounds, eigenvalue containment,
and Hilbert-Schmidt invariance theorems are jointly satisfiable on `ℝ²` via the
diagonal operator `T(x₀, x₁) = (3 x₀, 2 x₁)` with singular values `s = (3, 2)`.
-/
lemma extremal_norm_bounds_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (s : Fin 2 → ℝ)
      (μ : ℝ)
      (x : EuclideanSpace ℝ (Fin 2)),
      (∀ k : Fin 2, 0 ≤ s k) ∧
      (∀ k : Fin 2, (2 : ℝ) ≤ s k ∧ s k ≤ 3) ∧
      (∀ k : Fin 2, LinearMap.adjoint T (T (e k)) = ((s k : ℝ) ^ 2) • e k) ∧
      x ≠ 0 ∧
      T x = μ • x ∧
      (∑ k : Fin 2, s k ^ 2 = 13) := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let s : Fin 2 → ℝ := fun k => if k = 0 then 3 else 2
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 (fun k => s k * v k)
      map_add' := fun u v => by
        ext k
        simp [mul_add]
      map_smul' := fun c v => by
        ext k
        simp [mul_left_comm] }
  have h_sa : ∀ u v, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    apply Finset.sum_congr rfl
    intro k _
    change s k * v.ofLp k * u.ofLp k = v.ofLp k * (s k * u.ofLp k)
    ring
  have h_adj : LinearMap.adjoint T = T := by
    refine LinearMap.ext fun u => ?_
    apply ext_inner_left ℝ
    intro v
    rw [LinearMap.adjoint_inner_right, h_sa]
  have h_eig : ∀ k : Fin 2, LinearMap.adjoint T (T (e k)) = ((s k : ℝ) ^ 2) • e k := by
    intro k
    rw [h_adj]
    ext i
    simp only [T, e, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      PiLp.smul_apply, smul_eq_mul, EuclideanSpace.basisFun_apply]
    by_cases h : i = k
    · subst h
      simp [sq]
    · simp [h]
  refine ⟨T, e, s, 3, e 0, ?_, ?_, h_eig, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [s]
  · intro k
    fin_cases k <;> norm_num [s]
  · intro h_zero
    have h_norm := congrArg (fun v => ‖v‖) h_zero
    simp [e.orthonormal.1 0] at h_norm
  · ext i
    fin_cases i <;> simp [T, e, s, EuclideanSpace.basisFun_apply]
  · simp [Fin.sum_univ_two, s]
    norm_num

end HilbertSchmidtAndExtremalBounds

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.hilbert_schmidt_adjoint_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_adjoint_invariance

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.hilbert_schmidt_eq_sum_sq_singular_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hilbert_schmidt_eq_sum_sq_singular_values

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.extremal_norm_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extremal_norm_bounds

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.eigenvalue_containment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_containment

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.extremal_norm_bounds_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms extremal_norm_bounds_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
