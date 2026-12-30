-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.QuadraticFormNullityCriterionForPositiveOperators

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 3 (Positive Operators)
# Target: Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators
# Markdown Proof: [[Proof of Convex Cone Structure, Congruence Invariance, and Spectral Ordering of
  Positive Operators.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7C
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, `[NormedAddCommGroup W]`,
  `[InnerProductSpace 𝕜 W]`, and `[FiniteDimensional 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a complex number whose real part is zero and whose imaginary part
is zero equals zero.
-/
private lemma rclike_eq_zero_of_re_eq_zero_of_im_eq_zero
    {𝕜 : Type*} [RCLike 𝕜]
    (z : 𝕜)
    (h_re : RCLike.re z = 0)
    (h_im : RCLike.im z = 0) :
    z = 0 := by
  exact RCLike.ext (by simpa using h_re) (by simpa using h_im)

/--
Shows that the inner product `⟪T x, x⟫` for a self-adjoint operator `T` has
zero imaginary part.
-/
private lemma im_inner_self_eq_zero_of_isSymmetric
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_symm : T.IsSymmetric)
    (x : V) :
    RCLike.im (inner 𝕜 (T x) x) = 0 := by
  have h_conj : starRingEnd 𝕜 (inner 𝕜 (T x) x) = inner 𝕜 (T x) x := by
    rw [inner_conj_symm]
    exact (h_symm x x).symm
  have h_im_eq : RCLike.im (starRingEnd 𝕜 (inner 𝕜 (T x) x)) = RCLike.im (inner 𝕜 (T x) x) :=
    congrArg RCLike.im h_conj
  rw [RCLike.conj_im] at h_im_eq
  linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section ConvexConeAndKernel

/--
Shows that the set of positive operators is closed under nonnegative real
scalar multiplication.
-/
theorem positive_smul_nonneg
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (c : ℝ)
    (h_c : 0 ≤ c)
    (h_symm : T.IsSymmetric)
    (h_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)) :
    ((c : 𝕜) • T).IsSymmetric ∧
      ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (((c : 𝕜) • T) v) v) := by
  constructor
  · intro u v
    calc
      inner 𝕜 (((c : 𝕜) • T) u) v
          = starRingEnd 𝕜 (c : 𝕜) * inner 𝕜 (T u) v := by
              simp [inner_smul_left]
      _ = (c : 𝕜) * inner 𝕜 u (T v) := by
            rw [RCLike.conj_ofReal, h_symm u v]
      _ = inner 𝕜 u (((c : 𝕜) • T) v) := by
            simp [inner_smul_right]
  · intro v
    have h_calc :
        RCLike.re (inner 𝕜 (((c : 𝕜) • T) v) v) = c * RCLike.re (inner 𝕜 (T v) v) := by
      rw [LinearMap.smul_apply, inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul]
    rw [h_calc]
    exact mul_nonneg h_c (h_pos v)

/--
Shows that the set of positive operators is closed under addition.
-/
theorem positive_add
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (S T : V →ₗ[𝕜] V)
    (h_S_symm : S.IsSymmetric)
    (h_S_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (S v) v))
    (h_T_symm : T.IsSymmetric)
    (h_T_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)) :
    (S + T).IsSymmetric ∧
      ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((S + T) v) v) := by
  constructor
  · exact h_S_symm.add h_T_symm
  · intro v
    have h_expand :
        RCLike.re (inner 𝕜 ((S + T) v) v) =
          RCLike.re (inner 𝕜 (S v) v) + RCLike.re (inner 𝕜 (T v) v) := by
      rw [LinearMap.add_apply, inner_add_left, map_add]
    rw [h_expand]
    linarith [h_S_pos v, h_T_pos v]

/--
Establishes pointedness of the positive operator cone: if both `T` and `-T`
are positive operators on a finite-dimensional inner product space, then
`T = 0`.
-/
theorem positive_pointed
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_T_symm : T.IsSymmetric)
    (h_T_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v))
    (h_neg_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((-T) v) v)) :
    T = 0 := by
  ext v
  have h_re_zero : RCLike.re (inner 𝕜 (T v) v) = 0 := by
    have h_neg : RCLike.re (inner 𝕜 ((-T) v) v) = -RCLike.re (inner 𝕜 (T v) v) := by
      simp [inner_neg_left]
    linarith [h_T_pos v, h_neg_pos v]
  have h_im_zero : RCLike.im (inner 𝕜 (T v) v) = 0 :=
    im_inner_self_eq_zero_of_isSymmetric T h_T_symm v
  have h_inner_zero : inner 𝕜 (T v) v = 0 :=
    rclike_eq_zero_of_re_eq_zero_of_im_eq_zero _ h_re_zero h_im_zero
  exact quadratic_form_nullity_criterion_for_positive_operators
    T v h_T_symm h_T_pos h_inner_zero

/--
Establishes that for positive operators `S` and `T` on a finite-dimensional
inner product space, `ker (S + T) = ker S ⊓ ker T`.
-/
theorem ker_add_of_positive
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (S T : V →ₗ[𝕜] V)
    (h_S_symm : S.IsSymmetric)
    (h_S_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (S v) v))
    (h_T_symm : T.IsSymmetric)
    (h_T_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)) :
    LinearMap.ker (S + T) = LinearMap.ker S ⊓ LinearMap.ker T := by
  ext v
  constructor
  · intro hv
    have h_sum_zero : S v + T v = 0 := by
      simpa [LinearMap.mem_ker] using hv
    have h_inner_sum_zero :
        RCLike.re (inner 𝕜 (S v) v) + RCLike.re (inner 𝕜 (T v) v) = 0 := by
      have h_eq : inner 𝕜 (S v + T v) v = 0 := by
        rw [h_sum_zero, inner_zero_left]
      have h_re_eq : RCLike.re (inner 𝕜 (S v + T v) v) = 0 := by
        rw [h_eq, map_zero]
      rwa [inner_add_left, map_add] at h_re_eq
    have h_S_re_zero : RCLike.re (inner 𝕜 (S v) v) = 0 := by
      linarith [h_S_pos v, h_T_pos v]
    have h_T_re_zero : RCLike.re (inner 𝕜 (T v) v) = 0 := by
      linarith [h_S_pos v, h_T_pos v]
    have h_S_zero : inner 𝕜 (S v) v = 0 :=
      rclike_eq_zero_of_re_eq_zero_of_im_eq_zero _ h_S_re_zero
        (im_inner_self_eq_zero_of_isSymmetric S h_S_symm v)
    have h_T_zero : inner 𝕜 (T v) v = 0 :=
      rclike_eq_zero_of_re_eq_zero_of_im_eq_zero _ h_T_re_zero
        (im_inner_self_eq_zero_of_isSymmetric T h_T_symm v)
    refine ⟨?_, ?_⟩
    · exact quadratic_form_nullity_criterion_for_positive_operators
        S v h_S_symm h_S_pos h_S_zero
    · exact quadratic_form_nullity_criterion_for_positive_operators
        T v h_T_symm h_T_pos h_T_zero
  · intro hv
    rcases hv with ⟨hSv, hTv⟩
    have h1 : S v = 0 := hSv
    have h2 : T v = 0 := hTv
    change (S + T) v = 0
    simp [h1, h2]

end ConvexConeAndKernel

section CongruenceInvariance

/--
Establishes congruence invariance of positive operators: if `T` is a positive
operator on `V` and `S : W →ₗ[𝕜] V`, then `S.adjoint ∘ₗ T ∘ₗ S` is a positive
operator on `W`.
-/
theorem congruence_is_positive
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] V)
    (S : W →ₗ[𝕜] V)
    (h_T_symm : T.IsSymmetric)
    (h_T_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)) :
    (LinearMap.adjoint S ∘ₗ T ∘ₗ S).IsSymmetric ∧
      ∀ w : W, 0 ≤ RCLike.re (inner 𝕜 ((LinearMap.adjoint S ∘ₗ T ∘ₗ S) w) w) := by
  constructor
  · intro u w
    calc
      inner 𝕜 ((LinearMap.adjoint S ∘ₗ T ∘ₗ S) u) w
          = inner 𝕜 (T (S u)) (S w) := by
              simp [LinearMap.adjoint_inner_left]
      _ = inner 𝕜 (S u) (T (S w)) := h_T_symm (S u) (S w)
      _ = inner 𝕜 u ((LinearMap.adjoint S ∘ₗ T ∘ₗ S) w) := by
            simp [LinearMap.adjoint_inner_right]
  · intro w
    have h_eq :
        inner 𝕜 ((LinearMap.adjoint S ∘ₗ T ∘ₗ S) w) w = inner 𝕜 (T (S w)) (S w) := by
      simp [LinearMap.adjoint_inner_left]
    rw [h_eq]
    exact h_T_pos (S w)

end CongruenceInvariance

section SpectralOrdering

/--
Establishes the lower spectral bound for a self-adjoint operator `T` on a
finite-dimensional inner product space: `T - α I` is positive if and only if
every eigenvalue `μ` of `T` satisfies `α ≤ Re μ`.
-/
theorem lower_spectral_bound
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (α : ℝ)
    (h_symm : T.IsSymmetric) :
    (∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((T - (α : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) v) v)) ↔
      ∀ (μ : 𝕜) (v : V), v ≠ 0 → T v = μ • v → α ≤ RCLike.re μ := by
  constructor
  · intro h_pos μ v hv h_eig
    have h_nonneg : 0 ≤ RCLike.re (inner 𝕜 ((T - (α : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) v) v) :=
      h_pos v
    have h_eval : (T - (α : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) v = (μ - (α : 𝕜)) • v := by
      simp [h_eig, sub_smul]
    rw [h_eval, inner_smul_left] at h_nonneg
    have h_norm_eq : inner 𝕜 v v = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
      simpa [RCLike.ofReal_pow] using (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v)
    rw [h_norm_eq] at h_nonneg
    have h_re :
        RCLike.re (starRingEnd 𝕜 (μ - (α : 𝕜)) * ((‖v‖ ^ 2 : ℝ) : 𝕜)) =
          (RCLike.re μ - α) * ‖v‖ ^ 2 := by
      rw [mul_comm, RCLike.re_ofReal_mul, RCLike.conj_re, map_sub, RCLike.ofReal_re]
      ring
    rw [h_re] at h_nonneg
    have h_norm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    nlinarith
  · intro h_bound v
    let n : ℕ := Module.finrank 𝕜 V
    have hn : Module.finrank 𝕜 V = n := rfl
    let b : OrthonormalBasis (Fin n) 𝕜 V := h_symm.eigenvectorBasis hn
    have h_expand : v = ∑ i : Fin n, inner 𝕜 (b i) v • b i := (b.sum_repr' v).symm
    have h_apply :
        (T - (α : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) v =
          ∑ i : Fin n, (((h_symm.eigenvalues hn i - α : ℝ) : 𝕜) * inner 𝕜 (b i) v) • b i := by
      conv_lhs => rw [h_expand]
      simp only [map_sum, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      refine Finset.sum_congr rfl ?_
      intro i _
      have h_eig_i : T (b i) = ((h_symm.eigenvalues hn i : ℝ) : 𝕜) • b i :=
        h_symm.apply_eigenvectorBasis hn i
      rw [h_eig_i, smul_sub, smul_smul, smul_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    have h_inner_eq :
        RCLike.re (inner 𝕜 ((T - (α : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) v) v) =
          ∑ i : Fin n, (h_symm.eigenvalues hn i - α) * ‖inner 𝕜 (b i) v‖ ^ 2 := by
      rw [h_apply]
      conv_lhs => rw [h_expand]
      rw [sum_inner, map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [inner_sum, map_sum]
      rw [Finset.sum_eq_single i]
      · have h_bi_self : inner 𝕜 (b i) (b i) = 1 := by
          rw [inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]
          norm_num
        rw [inner_smul_left, inner_smul_right, h_bi_self, mul_one]
        have h_norm_sq : RCLike.re (starRingEnd 𝕜 (inner 𝕜 (b i) v) * inner 𝕜 (b i) v) =
            ‖inner 𝕜 (b i) v‖ ^ 2 := by
          rw [RCLike.conj_mul]
          simp
        rw [← h_expand]
        simp only [map_mul, RCLike.conj_ofReal]
        rw [mul_assoc, RCLike.re_ofReal_mul, h_norm_sq]
      · intro j _ hj
        rw [inner_smul_left, inner_smul_right, b.orthonormal.2 hj.symm]
        simp
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [h_inner_eq]
    refine Finset.sum_nonneg ?_
    intro i _
    have h_b_ne : b i ≠ 0 := by
      intro h0
      have h1 : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [h0, norm_zero] at h1
      norm_num at h1
    have h_ge : α ≤ h_symm.eigenvalues hn i := by
      have h_eig_i := h_bound ((h_symm.eigenvalues hn i : ℝ) : 𝕜) (b i) h_b_ne
        (h_symm.apply_eigenvectorBasis hn i)
      simpa [RCLike.ofReal_re] using h_eig_i
    exact mul_nonneg (by linarith) (sq_nonneg _)

/--
Establishes the upper spectral bound for a self-adjoint operator `T` on a
finite-dimensional inner product space: `α I - T` is positive if and only if
every eigenvalue `μ` of `T` satisfies `Re μ ≤ α`.
-/
theorem upper_spectral_bound
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (α : ℝ)
    (h_symm : T.IsSymmetric) :
    (∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (((α : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V) - T) v) v)) ↔
      ∀ (μ : 𝕜) (v : V), v ≠ 0 → T v = μ • v → RCLike.re μ ≤ α := by
  have h_neg_symm : (-T).IsSymmetric := by
    intro u w
    simp [h_symm u w]
  have h_lower := lower_spectral_bound (-T) (-α) h_neg_symm
  constructor
  · intro h_pos μ v hv h_eig
    have h_neg_pos :
        ∀ x : V,
          0 ≤ RCLike.re (inner 𝕜 (((-T) - ((-α : ℝ) : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) x) x) := by
      intro x
      have h_eq :
          ((-T) - ((-α : ℝ) : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) x =
            (((α : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) - T) x := by
        simp [sub_eq_add_neg, add_comm]
      rw [h_eq]
      exact h_pos x
    have h_bound := h_lower.mp h_neg_pos (-μ) v hv (by simp [h_eig])
    have : -α ≤ -RCLike.re μ := by simpa using h_bound
    linarith
  · intro h_bound v
    have h_neg_bound : ∀ (μ : 𝕜) (x : V), x ≠ 0 → (-T) x = μ • x → -α ≤ RCLike.re μ := by
      intro μ x hx h_eig
      have h_eig' : T x = (-μ) • x := by
        have := congrArg Neg.neg h_eig
        simpa using this
      have h_le := h_bound (-μ) x hx h_eig'
      have : -RCLike.re μ ≤ α := by simpa using h_le
      linarith
    have h_res := h_lower.mpr h_neg_bound v
    have h_eq :
        ((-T) - ((-α : ℝ) : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) v =
          (((α : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)) - T) v := by
      simp [sub_eq_add_neg, add_comm]
    rwa [h_eq] at h_res

end SpectralOrdering

section LoewnerOrder

/--
Establishes reflexivity of the Loewner partial order on self-adjoint operators.
-/
theorem loewner_refl
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (A : V →ₗ[𝕜] V) :
    (A - A).IsSymmetric ∧ ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((A - A) v) v) := by
  constructor
  · intro u w
    simp
  · intro v
    simp

/--
Establishes antisymmetry of the Loewner partial order on self-adjoint operators
on a finite-dimensional inner product space.
-/
theorem loewner_antisymm
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (A B : V →ₗ[𝕜] V)
    (h_A_symm : A.IsSymmetric)
    (h_B_symm : B.IsSymmetric)
    (h_AB : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((B - A) v) v))
    (h_BA : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((A - B) v) v)) :
    A = B := by
  have h_sub_symm : (B - A).IsSymmetric := h_B_symm.sub h_A_symm
  have h_neg_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((-(B - A)) v) v) := by
    intro v
    have h_eq : (-(B - A)) v = (A - B) v := by simp
    rw [h_eq]
    exact h_BA v
  have h_zero : B - A = 0 := positive_pointed (B - A) h_sub_symm h_AB h_neg_pos
  exact (sub_eq_zero.mp h_zero).symm

/--
Establishes transitivity of the Loewner partial order on self-adjoint operators.
-/
theorem loewner_trans
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (A B C : V →ₗ[𝕜] V)
    (h_AB : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((B - A) v) v))
    (h_BC : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((C - B) v) v)) :
    ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((C - A) v) v) := by
  intro v
  have h_split : (C - A) v = (C - B) v + (B - A) v := by
    simp [sub_eq_add_neg, add_assoc]
  rw [h_split, inner_add_left, map_add]
  linarith [h_AB v, h_BC v]

/--
Establishes congruence preservation of the Loewner partial order: if `A ⪯ B`
and `S : W →ₗ[𝕜] V`, then `S* A S ⪯ S* B S`.
-/
theorem loewner_congruence
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (A B : V →ₗ[𝕜] V)
    (S : W →ₗ[𝕜] V)
    (h_A_symm : A.IsSymmetric)
    (h_B_symm : B.IsSymmetric)
    (h_AB : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 ((B - A) v) v)) :
    (LinearMap.adjoint S ∘ₗ B ∘ₗ S - LinearMap.adjoint S ∘ₗ A ∘ₗ S).IsSymmetric ∧
      ∀ w : W,
        0 ≤ RCLike.re (inner 𝕜 ((LinearMap.adjoint S ∘ₗ B ∘ₗ S -
          LinearMap.adjoint S ∘ₗ A ∘ₗ S) w) w) := by
  have h_eq :
      LinearMap.adjoint S ∘ₗ B ∘ₗ S - LinearMap.adjoint S ∘ₗ A ∘ₗ S =
        LinearMap.adjoint S ∘ₗ (B - A) ∘ₗ S := by
    ext w
    simp [LinearMap.sub_apply, map_sub]
  rw [h_eq]
  exact congruence_is_positive (B - A) S (h_B_symm.sub h_A_symm) h_AB

end LoewnerOrder

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of the convex cone, congruence invariance,
spectral ordering, and Loewner order theorems are jointly satisfiable on `ℝ²`
by `S(x₁, x₂) = (x₁, 2x₂)`, `A(x₁, x₂) = (x₁, x₂)`, `B(x₁, x₂) = (2x₁, 3x₂)`,
and `α = 1`.
-/
lemma convex_cone_congruence_spectral_ordering_witness :
    ∃ (S A B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (α : ℝ),
      A.IsSymmetric ∧
      B.IsSymmetric ∧
      (∀ v, 0 ≤ RCLike.re (inner ℝ (A v) v)) ∧
      (∀ v, 0 ≤ RCLike.re (inner ℝ (B v) v)) ∧
      (∀ v, 0 ≤ RCLike.re (inner ℝ ((B - A) v) v)) ∧
      (∀ v,
        0 ≤ RCLike.re (inner ℝ
          ((B - (α : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))) v)
          v)) ∧
      S ≠ 0 ∧ A ≠ 0 ∧ B ≠ A := by
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, 2 * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  let A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
  let B : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![2 * x 0, 3 * x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring }
  refine ⟨S, A, B, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; simp [A]
  · intro x y
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_two, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    ring
  · intro v
    simp only [A, LinearMap.id_apply, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_two, dotProduct, star_trivial]
    nlinarith [mul_self_nonneg (v.ofLp 0), mul_self_nonneg (v.ofLp 1)]
  · intro v
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, RCLike.re_to_real,
      EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
    nlinarith [mul_self_nonneg (v.ofLp 0), mul_self_nonneg (v.ofLp 1)]
  · intro v
    simp only [B, A, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct,
      Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, PiLp.sub_apply]
    nlinarith [mul_self_nonneg (v.ofLp 0), mul_self_nonneg (v.ofLp 1)]
  · intro v
    simp only [B, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      LinearMap.id_apply, one_smul, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_two, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
      PiLp.sub_apply]
    nlinarith [mul_self_nonneg (v.ofLp 0), mul_self_nonneg (v.ofLp 1)]
  · intro hS
    have h1 : (S (WithLp.toLp 2 ![1, 0])) 0 = 0 := by rw [hS]; rfl
    simp [S] at h1
  · intro hA
    have h1 : (A (WithLp.toLp 2 ![1, 0])) 0 = 0 := by rw [hA]; rfl
    simp [A] at h1
  · intro hBA
    have h1 : (B (WithLp.toLp 2 ![1, 0])) 0 = (A (WithLp.toLp 2 ![1, 0])) 0 := by
      rw [hBA]
    simp [B, A] at h1

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.positive_smul_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_smul_nonneg

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.positive_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.positive_pointed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_pointed

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.ker_add_of_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ker_add_of_positive

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.congruence_is_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms congruence_is_positive

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.lower_spectral_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lower_spectral_bound

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.upper_spectral_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upper_spectral_bound

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.loewner_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loewner_refl

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.loewner_antisymm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loewner_antisymm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.loewner_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loewner_trans

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.loewner_congruence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms loewner_congruence

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.convex_cone_congruence_spectral_ordering_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convex_cone_congruence_spectral_ordering_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
