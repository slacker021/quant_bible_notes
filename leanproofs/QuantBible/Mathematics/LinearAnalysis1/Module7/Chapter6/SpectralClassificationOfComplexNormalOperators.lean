-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 6 - Consequences of Singular Value Decomposition
# Target: Theorem: Spectral Classification of Complex Normal Operators
# Markdown Proof: [[Proof of Spectral Classification of Complex Normal Operators]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7 (Spectral Classification)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`,
  `[InnerProductSpace ℂ V]`, `[FiniteDimensional ℂ V]`, and `[Fintype (Fin n)]`
  (automatic). The spectral diagonalization of the normal operator `T` is
  represented via an orthonormal eigenbasis `e : OrthonormalBasis (Fin n) ℂ V`
  and eigenvalues `lam : Fin n → ℂ` satisfying `∀ k, T (e k) = lam k • e k`,
  matching equations (1) and (2) of the Markdown proof.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open scoped ComplexOrder InnerProductSpace

section SpectralClassification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable {n : ℕ}

-- Zone 4: Private Algebraic Helper Lemmas

omit [FiniteDimensional ℂ V] in
/--
Verifies that two linear operators on `V` are equal if and only if they agree
on every vector of an orthonormal basis.
-/
private lemma eq_iff_apply_basis_eq
    (e : OrthonormalBasis (Fin n) ℂ V)
    (S T : V →ₗ[ℂ] V) :
    S = T ↔ ∀ k : Fin n, S (e k) = T (e k) := by
  constructor
  · intro h k
    rw [h]
  · intro h
    exact e.toBasis.ext h

/--
Verifies that for a normal operator `T`, every eigenvector `e k` with eigenvalue
`lam k` is an eigenvector of the adjoint `T*` with eigenvalue `starRingEnd ℂ (lam k)`.
-/
private lemma adjoint_apply_of_normal
    (T : V →ₗ[ℂ] V)
    (h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T)
    (v : V)
    (μ : ℂ)
    (hv : T v = μ • v) :
    LinearMap.adjoint T v = starRingEnd ℂ μ • v := by
  let S : V →ₗ[ℂ] V := T - μ • LinearMap.id
  have h_shift_adj :
      LinearMap.adjoint S = LinearMap.adjoint T - starRingEnd ℂ μ • LinearMap.id := by
    simp [S, map_sub, map_smulₛₗ]
  have h_shift_normal : LinearMap.adjoint S * S = S * LinearMap.adjoint S := by
    rw [h_shift_adj]
    simp only [S, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm]
    have h_id_l : ∀ A : V →ₗ[ℂ] V, LinearMap.id * A = A := fun A => rfl
    have h_id_r : ∀ A : V →ₗ[ℂ] V, A * LinearMap.id = A := fun A => rfl
    simp only [h_id_l, h_id_r, smul_sub]
    rw [h_normal, smul_smul, smul_smul, mul_comm (starRingEnd ℂ μ) μ]
    abel
  have h_norm_eq :
      ‖LinearMap.adjoint S v‖ ^ 2 = ‖S v‖ ^ 2 := by
    have h1 : ⟪LinearMap.adjoint S v, LinearMap.adjoint S v⟫_ℂ = ⟪S v, S v⟫_ℂ := by
      rw [LinearMap.adjoint_inner_right,
        ← mul_apply_eq_comp, ← h_shift_normal, mul_apply_eq_comp,
        LinearMap.adjoint_inner_left]
    have h2 := congr_arg Complex.re h1
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using h2
  have h_zero : S v = 0 := by
    simp [S, hv]
  have h_adj_zero : LinearMap.adjoint S v = 0 := by
    rw [h_zero, norm_zero, zero_pow two_ne_zero] at h_norm_eq
    have h_n : ‖LinearMap.adjoint S v‖ = 0 := by
      nlinarith [norm_nonneg (LinearMap.adjoint S v)]
    exact norm_eq_zero.mp h_n
  rw [h_shift_adj] at h_adj_zero
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at h_adj_zero
  exact h_adj_zero

/--
Computes the spectrum characterization for a diagonalizable operator with
orthonormal eigenbasis `e` and eigenvalues `lam`.
-/
private lemma mem_eigenvalues_iff
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (lam : Fin n → ℂ)
    (h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k)
    (μ : ℂ) :
    (∃ v : V, v ≠ 0 ∧ T v = μ • v) ↔ ∃ k : Fin n, μ = lam k := by
  constructor
  · rintro ⟨v, hv_ne, hv_eig⟩
    have h_pos : 0 < ∑ k : Fin n, ‖⟪e k, v⟫_ℂ‖ ^ 2 := by
      rw [e.sum_sq_norm_inner_right]
      exact pow_pos (norm_pos_iff.mpr hv_ne) 2
    obtain ⟨j, _, hj_pos⟩ : ∃ j ∈ Finset.univ, 0 < ‖⟪e j, v⟫_ℂ‖ ^ 2 := by
      by_contra h
      push Not at h
      have h_le : ∑ k : Fin n, ‖⟪e k, v⟫_ℂ‖ ^ 2 ≤ 0 :=
        Finset.sum_nonpos (fun k hk => h k hk)
      linarith
    have hj_ne : ⟪e j, v⟫_ℂ ≠ 0 := by
      intro h0
      simp [h0] at hj_pos
    have h_adj := adjoint_apply_of_normal T h_normal (e j) (lam j) (h_eig j)
    have h_eq : μ * ⟪e j, v⟫_ℂ = lam j * ⟪e j, v⟫_ℂ := by
      calc
        μ * ⟪e j, v⟫_ℂ = ⟪e j, μ • v⟫_ℂ := by rw [inner_smul_right]
        _ = ⟪e j, T v⟫_ℂ := by rw [hv_eig]
        _ = ⟪LinearMap.adjoint T (e j), v⟫_ℂ := by rw [LinearMap.adjoint_inner_left]
        _ = ⟪starRingEnd ℂ (lam j) • e j, v⟫_ℂ := by rw [h_adj]
        _ = lam j * ⟪e j, v⟫_ℂ := by simp [inner_smul_left]
    exact ⟨j, mul_right_cancel₀ hj_ne h_eq⟩
  · rintro ⟨k, rfl⟩
    refine ⟨e k, ?_, h_eig k⟩
    intro h0
    have h1 : ‖e k‖ = 1 := e.orthonormal.1 k
    rw [h0, norm_zero] at h1
    norm_num at h1

-- Zone 5: Primary Target Theorems (Rows 1 through 7)

/--
Row 1: A normal operator is invertible (injective on a finite-dimensional space)
if and only if every eigenvalue is nonzero.
-/
theorem spectral_classification_invertible
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (lam : Fin n → ℂ)
    (h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k) :
    Function.Injective T ↔ ∀ k : Fin n, lam k ≠ 0 := by
  constructor
  · intro h_inj k hk
    have h_zero : T (e k) = T 0 := by
      rw [h_eig k, hk, zero_smul, map_zero]
    have hek : e k = 0 := h_inj h_zero
    have h1 : ‖e k‖ = 1 := e.orthonormal.1 k
    rw [hek, norm_zero] at h1
    norm_num at h1
  · intro h_ne
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have h_eig0 : ∃ v : V, v ≠ 0 ∧ T v = (0 : ℂ) • v := by
      exact ⟨v, hv_ne, by simpa using hv⟩
    obtain ⟨k, hk⟩ := (mem_eigenvalues_iff T e lam h_normal h_eig 0).mp h_eig0
    exact h_ne k hk.symm

/--
Row 2: A normal operator is self-adjoint if and only if every eigenvalue is real.
-/
theorem spectral_classification_self_adjoint
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (lam : Fin n → ℂ)
    (h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k) :
    LinearMap.adjoint T = T ↔ ∀ k : Fin n, starRingEnd ℂ (lam k) = lam k := by
  rw [eq_iff_apply_basis_eq e]
  constructor
  · intro h k
    have hk := h k
    rw [adjoint_apply_of_normal T h_normal (e k) (lam k) (h_eig k), h_eig k] at hk
    have h_sub : (starRingEnd ℂ (lam k) - lam k) • e k = 0 := by
      rw [sub_smul, hk, sub_self]
    have hek_ne : e k ≠ 0 := by
      intro h0
      have h1 : ‖e k‖ = 1 := e.orthonormal.1 k
      rw [h0, norm_zero] at h1
      norm_num at h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h_sub).resolve_right hek_ne)
  · intro h k
    rw [adjoint_apply_of_normal T h_normal (e k) (lam k) (h_eig k), h_eig k, h k]

/--
Row 3: A normal operator is skew-adjoint if and only if every eigenvalue has
zero real part.
-/
theorem spectral_classification_skew_adjoint
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (lam : Fin n → ℂ)
    (h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k) :
    LinearMap.adjoint T = -T ↔ ∀ k : Fin n, (lam k).re = 0 := by
  rw [eq_iff_apply_basis_eq e]
  constructor
  · intro h k
    have hk := h k
    rw [LinearMap.neg_apply, adjoint_apply_of_normal T h_normal (e k) (lam k) (h_eig k),
      h_eig k, ← neg_smul] at hk
    have h_sub : (starRingEnd ℂ (lam k) + lam k) • e k = 0 := by
      rw [add_smul, hk, neg_smul, neg_add_cancel]
    have hek_ne : e k ≠ 0 := by
      intro h0
      have h1 : ‖e k‖ = 1 := e.orthonormal.1 k
      rw [h0, norm_zero] at h1
      norm_num at h1
    have h_eq : starRingEnd ℂ (lam k) + lam k = 0 :=
      (smul_eq_zero.mp h_sub).resolve_right hek_ne
    have h_re := congr_arg Complex.re h_eq
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at h_re
    linarith
  · intro h k
    rw [LinearMap.neg_apply, adjoint_apply_of_normal T h_normal (e k) (lam k) (h_eig k),
      h_eig k, ← neg_smul]
    congr 1
    apply Complex.ext
    · simp [h k]
    · simp

/--
Row 4: A normal operator is a self-adjoint idempotent (orthogonal projection)
if and only if every eigenvalue lies in `{0, 1}`.
-/
theorem spectral_classification_orthogonal_projection
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (lam : Fin n → ℂ)
    (h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k) :
    (T * T = T ∧ LinearMap.adjoint T = T) ↔ ∀ k : Fin n, lam k = 0 ∨ lam k = 1 := by
  constructor
  · rintro ⟨h_idem, _⟩ k
    have hk : (T * T) (e k) = T (e k) := by rw [h_idem]
    rw [mul_apply_eq_comp, h_eig k, map_smul, h_eig k, smul_smul] at hk
    have h_sub : (lam k * lam k - lam k) • e k = 0 := by
      rw [sub_smul, hk, sub_self]
    have hek_ne : e k ≠ 0 := by
      intro h0
      have h1 : ‖e k‖ = 1 := e.orthonormal.1 k
      rw [h0, norm_zero] at h1
      norm_num at h1
    have h_sq : lam k * lam k - lam k = 0 :=
      (smul_eq_zero.mp h_sub).resolve_right hek_ne
    have h_fac : lam k * (lam k - 1) = 0 := by
      calc
        lam k * (lam k - 1) = lam k * lam k - lam k := by ring
        _ = 0 := h_sq
    rcases mul_eq_zero.mp h_fac with h0 | h1
    · left; exact h0
    · right; exact sub_eq_zero.mp h1
  · intro h
    constructor
    · rw [eq_iff_apply_basis_eq e]
      intro k
      rw [mul_apply_eq_comp, h_eig k, map_smul, h_eig k, smul_smul]
      rcases h k with hk | hk <;> simp [hk]
    · rw [spectral_classification_self_adjoint T e lam h_normal h_eig]
      intro k
      rcases h k with hk | hk <;> simp [hk]

/--
Row 5: A normal operator is positive (self-adjoint with nonnegative quadratic
form) if and only if every eigenvalue is real and nonnegative.
-/
theorem spectral_classification_positive
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (lam : Fin n → ℂ)
    (h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k) :
    (LinearMap.adjoint T = T ∧ ∀ v : V, 0 ≤ (⟪T v, v⟫_ℂ).re) ↔
      ∀ k : Fin n, starRingEnd ℂ (lam k) = lam k ∧ 0 ≤ (lam k).re := by
  constructor
  · rintro ⟨h_sa, h_pos⟩ k
    have h_real : starRingEnd ℂ (lam k) = lam k :=
      (spectral_classification_self_adjoint T e lam h_normal h_eig).mp h_sa k
    refine ⟨h_real, ?_⟩
    have h_inner := h_pos (e k)
    have h_eval : ⟪T (e k), e k⟫_ℂ = starRingEnd ℂ (lam k) := by
      rw [h_eig k, inner_smul_left, orthonormal_iff_ite.mp e.orthonormal k k]
      simp
    rw [h_eval, h_real] at h_inner
    exact h_inner
  · intro h
    have h_sa : LinearMap.adjoint T = T :=
      (spectral_classification_self_adjoint T e lam h_normal h_eig).mpr
        (fun k => (h k).1)
    refine ⟨h_sa, ?_⟩
    intro v
    have h_exp : v = ∑ k : Fin n, ⟪e k, v⟫_ℂ • e k := (e.sum_repr' v).symm
    have h_Tv : T v = ∑ k : Fin n, (lam k * ⟪e k, v⟫_ℂ) • e k := by
      calc
        T v = T (∑ k : Fin n, ⟪e k, v⟫_ℂ • e k) := by conv_lhs => rw [h_exp]
        _ = ∑ k : Fin n, ⟪e k, v⟫_ℂ • T (e k) := by rw [map_sum]; simp [map_smul]
        _ = ∑ k : Fin n, (lam k * ⟪e k, v⟫_ℂ) • e k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [h_eig k, smul_smul, mul_comm]
    have h_inner_eq :
        ⟪T v, v⟫_ℂ = ∑ k : Fin n, starRingEnd ℂ (lam k) * ((‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      have h_lhs :
          ⟪T v, v⟫_ℂ =
          ⟪∑ k : Fin n, (lam k * ⟪e k, v⟫_ℂ) • e k, ∑ j : Fin n, ⟪e j, v⟫_ℂ • e j⟫_ℂ := by
        rw [h_Tv]
        exact congrArg (fun x => ⟪∑ k : Fin n, (lam k * ⟪e k, v⟫_ℂ) • e k, x⟫_ℂ) h_exp
      rw [h_lhs, sum_inner]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_sum]
      have h_single :
          ∑ j : Fin n, ⟪(lam k * ⟪e k, v⟫_ℂ) • e k, ⟪e j, v⟫_ℂ • e j⟫_ℂ =
          ⟪(lam k * ⟪e k, v⟫_ℂ) • e k, ⟪e k, v⟫_ℂ • e k⟫_ℂ := by
        refine Finset.sum_eq_single k ?_ (fun hk => absurd (Finset.mem_univ k) hk)
        intro j _ hj
        rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k j]
        simp [Ne.symm hj]
      rw [h_single, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k k]
      simp only [↓reduceIte, mul_one, map_mul]
      calc
        starRingEnd ℂ (lam k) * starRingEnd ℂ ⟪e k, v⟫_ℂ * ⟪e k, v⟫_ℂ
            = starRingEnd ℂ (lam k) * (⟪e k, v⟫_ℂ * starRingEnd ℂ ⟪e k, v⟫_ℂ) := by ring
        _ = starRingEnd ℂ (lam k) * ((‖⟪e k, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h_inner_eq, Complex.re_sum]
    refine Finset.sum_nonneg fun k _ => ?_
    have hk_real := (h k).1
    have hk_nonneg := (h k).2
    rw [hk_real]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg hk_nonneg (sq_nonneg _)

/--
Row 6: A normal operator is unitary (`T* T = I`) if and only if every eigenvalue
lies on the unit circle (`‖lam k‖ = 1`).
-/
theorem spectral_classification_unitary
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (lam : Fin n → ℂ)
    (h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k) :
    LinearMap.adjoint T * T = LinearMap.id ↔ ∀ k : Fin n, ‖lam k‖ = 1 := by
  rw [eq_iff_apply_basis_eq e]
  constructor
  · intro h k
    have hk := h k
    rw [mul_apply_eq_comp, h_eig k, map_smul,
      adjoint_apply_of_normal T h_normal (e k) (lam k) (h_eig k),
      smul_smul, LinearMap.id_apply] at hk
    have h_sub : (lam k * starRingEnd ℂ (lam k) - 1) • e k = 0 := by
      rw [sub_smul, one_smul, hk, sub_self]
    have hek_ne : e k ≠ 0 := by
      intro h0
      have h1 : ‖e k‖ = 1 := e.orthonormal.1 k
      rw [h0, norm_zero] at h1
      norm_num at h1
    have h_eq : lam k * starRingEnd ℂ (lam k) = 1 :=
      sub_eq_zero.mp ((smul_eq_zero.mp h_sub).resolve_right hek_ne)
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h_eq
    have h_sq : ‖lam k‖ ^ 2 = 1 := by exact_mod_cast h_eq
    nlinarith [norm_nonneg (lam k)]
  · intro h k
    rw [mul_apply_eq_comp, h_eig k, map_smul,
      adjoint_apply_of_normal T h_normal (e k) (lam k) (h_eig k),
      smul_smul, LinearMap.id_apply]
    have h_eq : lam k * starRingEnd ℂ (lam k) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h k]
      norm_num
    rw [h_eq, one_smul]

/--
Row 7: A normal operator is a strict contraction (`‖T.toContinuousLinearMap‖ < 1`)
if and only if every eigenvalue satisfies `‖lam k‖ < 1`.
-/
theorem spectral_classification_strict_contraction
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (lam : Fin n → ℂ)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k) :
    ‖T.toContinuousLinearMap‖ < 1 ↔ ∀ k : Fin n, ‖lam k‖ < 1 := by
  constructor
  · intro h_op k
    have h_le : ‖T.toContinuousLinearMap (e k)‖ ≤ ‖T.toContinuousLinearMap‖ * ‖e k‖ :=
      ContinuousLinearMap.le_opNorm T.toContinuousLinearMap (e k)
    have h_ek : ‖e k‖ = 1 := e.orthonormal.1 k
    have h_Tek : ‖T.toContinuousLinearMap (e k)‖ = ‖lam k‖ := by
      change ‖T (e k)‖ = ‖lam k‖
      rw [h_eig k, norm_smul, h_ek, mul_one]
    rw [h_Tek, h_ek, mul_one] at h_le
    linarith
  · intro h_lt
    by_cases hn : n = 0
    · subst hn
      have h_zero : ‖T.toContinuousLinearMap‖ = 0 := by
        apply le_antisymm _ (norm_nonneg _)
        apply ContinuousLinearMap.opNorm_le_bound _ (le_refl 0)
        intro v
        have hv : v = 0 := by
          rw [← e.sum_repr' v]
          simp
        rw [hv, map_zero, norm_zero, mul_zero]
      linarith
    · have h_nonempty : (Finset.univ : Finset (Fin n)).Nonempty := by
        exact ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun k => ‖lam k‖) h_nonempty
      have h_op_le : ‖T.toContinuousLinearMap‖ ≤ ‖lam j‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        intro v
        have h_exp : v = ∑ k : Fin n, ⟪e k, v⟫_ℂ • e k := (e.sum_repr' v).symm
        have h_Tv : T v = ∑ k : Fin n, (lam k * ⟪e k, v⟫_ℂ) • e k := by
          calc
            T v = T (∑ k : Fin n, ⟪e k, v⟫_ℂ • e k) := by conv_lhs => rw [h_exp]
            _ = ∑ k : Fin n, ⟪e k, v⟫_ℂ • T (e k) := by rw [map_sum]; simp [map_smul]
            _ = ∑ k : Fin n, (lam k * ⟪e k, v⟫_ℂ) • e k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [h_eig k, smul_smul, mul_comm]
        have h_sq_le : ‖T v‖ ^ 2 ≤ (‖lam j‖ * ‖v‖) ^ 2 := by
          have h_parseval : ‖T v‖ ^ 2 = ∑ k : Fin n, ‖lam k * ⟪e k, v⟫_ℂ‖ ^ 2 := by
            rw [← e.sum_sq_norm_inner_right (T v)]
            refine Finset.sum_congr rfl fun k _ => ?_
            congr 2
            rw [h_Tv, inner_sum]
            have h_single :
                ∑ m : Fin n, ⟪e k, (lam m * ⟪e m, v⟫_ℂ) • e m⟫_ℂ =
                ⟪e k, (lam k * ⟪e k, v⟫_ℂ) • e k⟫_ℂ := by
              refine Finset.sum_eq_single k ?_ (fun hk => absurd (Finset.mem_univ k) hk)
              intro m _ hm
              rw [inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k m]
              simp [Ne.symm hm]
            rw [h_single, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k k]
            simp
          rw [h_parseval, mul_pow, ← e.sum_sq_norm_inner_right v, Finset.mul_sum]
          refine Finset.sum_le_sum fun k _ => ?_
          rw [norm_mul, mul_pow]
          have hk_le : ‖lam k‖ ≤ ‖lam j‖ := hj_max k (Finset.mem_univ k)
          have h_sq_k : ‖lam k‖ ^ 2 ≤ ‖lam j‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hk_le 2
          exact mul_le_mul_of_nonneg_right h_sq_k (sq_nonneg _)
        change ‖T v‖ ≤ ‖lam j‖ * ‖v‖
        nlinarith [norm_nonneg (T v), norm_nonneg (lam j), norm_nonneg v,
          mul_nonneg (norm_nonneg (lam j)) (norm_nonneg v)]
      linarith [h_lt j]

end SpectralClassification

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of the spectral classification theorems are
jointly satisfiable on `ℂ²` via the diagonal normal operator
`T(z₁, z₂) = (i z₁, -i z₂)` with eigenvalues `i` and `-i`.
-/
lemma spectral_classification_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)))
      (lam : Fin 2 → ℂ),
      LinearMap.adjoint T * T = T * LinearMap.adjoint T ∧
      (∀ k : Fin 2, T (e k) = lam k • e k) ∧
      Function.Injective T ∧
      LinearMap.adjoint T = -T ∧
      LinearMap.adjoint T * T = LinearMap.id ∧
      lam 0 ≠ lam 1 := by
  let e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let lam : Fin 2 → ℂ := fun k => if k = 0 then Complex.I else -Complex.I
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    e.toBasis.constr ℂ (fun k => lam k • e k)
  have h_eig : ∀ k : Fin 2, T (e k) = lam k • e k := by
    intro k
    simp [T]
  have h_adj : ∀ k : Fin 2, LinearMap.adjoint T (e k) = starRingEnd ℂ (lam k) • e k := by
    intro k
    apply e.repr.injective
    ext j
    simp only [OrthonormalBasis.repr_apply_apply, LinearMap.adjoint_inner_right, h_eig j,
      inner_smul_right, inner_smul_left]
    by_cases hjk : j = k
    · subst hjk
      simp [orthonormal_iff_ite.mp e.orthonormal]
    · simp [orthonormal_iff_ite.mp e.orthonormal, hjk]
  have h_normal : LinearMap.adjoint T * T = T * LinearMap.adjoint T := by
    rw [eq_iff_apply_basis_eq e]
    intro k
    rw [mul_apply_eq_comp, mul_apply_eq_comp, h_eig k, map_smul, h_adj k,
      map_smul, h_eig k, smul_smul, smul_smul, mul_comm]
  refine ⟨T, e, lam, h_normal, h_eig, ?_, ?_, ?_, ?_⟩
  · rw [spectral_classification_invertible T e lam h_normal h_eig]
    intro k
    fin_cases k <;> simp [lam, Complex.I_ne_zero]
  · rw [spectral_classification_skew_adjoint T e lam h_normal h_eig]
    intro k
    fin_cases k <;> simp [lam]
  · rw [spectral_classification_unitary T e lam h_normal h_eig]
    intro k
    fin_cases k <;> simp [lam, Complex.norm_I]
  · simp [lam]
    intro h
    have h_im := congr_arg Complex.im h
    norm_num at h_im

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.spectral_classification_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_classification_invertible

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.spectral_classification_self_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_classification_self_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.spectral_classification_skew_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_classification_skew_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.spectral_classification_orthogonal_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_classification_orthogonal_projection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.spectral_classification_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_classification_positive

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.spectral_classification_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_classification_unitary

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.spectral_classification_strict_contraction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_classification_strict_contraction

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.spectral_classification_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_classification_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
