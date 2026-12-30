/-
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Theorem: Norm-Equality Characterization of Normal Operators
# Markdown Proof: [[Proof of Norm-Equality Characterization of Normal Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` (capturing `𝕜 ∈ {ℝ, ℂ}`),
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; canonical Mathlib inner product space types and `LinearMap.adjoint` are used.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expresses the real part of the quadratic form of `T* T - T T*` as the difference
of squared norms `‖T v‖^2 - ‖T* v‖^2`.
-/
private lemma re_inner_commutator_eq_norm_sq_sub
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) (v : V) :
    RCLike.re (inner 𝕜 ((LinearMap.adjoint T ∘ₗ T - T ∘ₗ LinearMap.adjoint T) v) v) =
      ‖T v‖ ^ 2 - ‖LinearMap.adjoint T v‖ ^ 2 := by
  have h_sub :
      inner 𝕜 ((LinearMap.adjoint T ∘ₗ T - T ∘ₗ LinearMap.adjoint T) v) v =
        inner 𝕜 (T v) (T v) - inner 𝕜 (LinearMap.adjoint T v) (LinearMap.adjoint T v) := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left]
    rw [LinearMap.adjoint_inner_left]
    have h_adj :
        inner 𝕜 (T (LinearMap.adjoint T v)) v =
          inner 𝕜 (LinearMap.adjoint T v) (LinearMap.adjoint T v) := by
      rw [← LinearMap.adjoint_inner_right]
    rw [h_adj]
  rw [h_sub, map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq]

/--
Establishes that the self-commutator `A = T* T - T T*` is self-adjoint (`A.IsSymmetric`).
-/
private lemma commutator_isSymmetric
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    (LinearMap.adjoint T ∘ₗ T - T ∘ₗ LinearMap.adjoint T).IsSymmetric := by
  intro u v
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, inner_sub_left, inner_sub_right]
  have h1 : inner 𝕜 (LinearMap.adjoint T (T u)) v = inner 𝕜 u (LinearMap.adjoint T (T v)) := by
    rw [LinearMap.adjoint_inner_left, ← LinearMap.adjoint_inner_right]
  have h2 : inner 𝕜 (T (LinearMap.adjoint T u)) v = inner 𝕜 u (T (LinearMap.adjoint T v)) := by
    rw [← LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_left]
  rw [h1, h2]

/--
Shows that a self-adjoint operator with non-negative quadratic form whose diagonal
entry vanishes at a vector `u` must annihilate `u`.
-/
private lemma apply_eq_zero_of_isSymmetric_nonneg_diag_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (A : V →ₗ[𝕜] V)
    (h_sa : A.IsSymmetric)
    (h_nonneg : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (A v) v))
    (u : V)
    (h_diag : RCLike.re (inner 𝕜 (A u) u) = 0) :
    A u = 0 := by
  have h_orth : ∀ w : V, inner 𝕜 (A u) w = 0 := by
    intro w
    by_contra h_ne
    have h_pos_sq : 0 < ‖inner 𝕜 (A u) w‖ ^ 2 := by positivity
    let α : 𝕜 := inner 𝕜 (A u) w
    let q : ℝ := RCLike.re (inner 𝕜 (A w) w)
    have h_q_nonneg : 0 ≤ q := h_nonneg w
    have h_mul_self : α * starRingEnd 𝕜 α = ((‖α‖ ^ 2 : ℝ) : 𝕜) := by
      rw [RCLike.mul_conj]; simp
    have h_mul_self' : starRingEnd 𝕜 α * α = ((‖α‖ ^ 2 : ℝ) : 𝕜) := by
      rw [mul_comm, h_mul_self]
    have h_quad : ∀ t : ℝ, 0 ≤ 2 * t + t ^ 2 * q := by
      intro t
      let c : 𝕜 := (t : 𝕜) * starRingEnd 𝕜 α
      have h_eval : 0 ≤ RCLike.re (inner 𝕜 (A (u + c • w)) (u + c • w)) :=
        h_nonneg (u + c • w)
      have h_sym_uw : inner 𝕜 (A w) u = starRingEnd 𝕜 α := by
        rw [h_sa w u, inner_conj_symm]
      have h_exp :
          RCLike.re (inner 𝕜 (A (u + c • w)) (u + c • w)) =
            RCLike.re (inner 𝕜 (A u) u) +
              2 * t * ‖α‖ ^ 2 +
              t ^ 2 * ‖α‖ ^ 2 * q := by
        rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, h_sym_uw]
        simp only [map_add, c, map_mul, RCLike.conj_ofReal, starRingEnd_self_apply]
        have h_re_1 : RCLike.re ((t : 𝕜) * starRingEnd 𝕜 α * α) = t * ‖α‖ ^ 2 := by
          rw [mul_assoc, h_mul_self', RCLike.re_ofReal_mul, RCLike.ofReal_re]
        have h_re_2 : RCLike.re ((t : 𝕜) * α * starRingEnd 𝕜 α) = t * ‖α‖ ^ 2 := by
          rw [mul_assoc, h_mul_self, RCLike.re_ofReal_mul, RCLike.ofReal_re]
        have h_re_3 :
            RCLike.re ((t : 𝕜) * α * ((t : 𝕜) * starRingEnd 𝕜 α * inner 𝕜 (A w) w)) =
              t ^ 2 * ‖α‖ ^ 2 * q := by
          have h_assoc :
              (t : 𝕜) * α * ((t : 𝕜) * starRingEnd 𝕜 α * inner 𝕜 (A w) w) =
                ((t ^ 2 * ‖α‖ ^ 2 : ℝ) : 𝕜) * inner 𝕜 (A w) w := by
            push_cast
            have h_eq : (t : 𝕜) * α * ((t : 𝕜) * starRingEnd 𝕜 α * inner 𝕜 (A w) w) =
                (t : 𝕜) ^ 2 * (α * starRingEnd 𝕜 α) * inner 𝕜 (A w) w := by ring
            rw [h_eq, h_mul_self]
            push_cast
            ring
          rw [h_assoc, RCLike.re_ofReal_mul]
        rw [h_re_1, h_re_2, h_re_3]
        ring
      rw [h_exp, h_diag, zero_add] at h_eval
      nlinarith
    by_cases h_q0 : q = 0
    · have h_bad := h_quad (-1)
      rw [h_q0] at h_bad
      linarith
    · have h_q_pos : 0 < q := lt_of_le_of_ne h_q_nonneg (Ne.symm h_q0)
      have h_bad := h_quad (-1 / q)
      have h_calc : 2 * (-1 / q) + (-1 / q) ^ 2 * q = -1 / q := by
        field_simp [h_q0]
        ring
      rw [h_calc] at h_bad
      have h_neg : -1 / q < 0 := div_neg_of_neg_of_pos (by norm_num) h_q_pos
      linarith
  exact inner_self_eq_zero.mp (h_orth (A u))

/--
Deduces normality (`T* T = T T*`) from the pointwise norm inequality `‖T* v‖ ≤ ‖T v‖`
on a finite-dimensional inner product space using Parseval's identity.
-/
private lemma normal_of_adjoint_norm_le
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_le : ∀ v : V, ‖LinearMap.adjoint T v‖ ≤ ‖T v‖) :
    LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T := by
  let A : V →ₗ[𝕜] V := LinearMap.adjoint T ∘ₗ T - T ∘ₗ LinearMap.adjoint T
  have h_nonneg : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (A v) v) := by
    intro v
    rw [re_inner_commutator_eq_norm_sq_sub]
    have h_sq_le : ‖LinearMap.adjoint T v‖ ^ 2 ≤ ‖T v‖ ^ 2 := by
      nlinarith [h_le v, norm_nonneg (LinearMap.adjoint T v), norm_nonneg (T v)]
    linarith
  let b := stdOrthonormalBasis 𝕜 V
  have h_parseval :
      ∑ k, ‖T (b k)‖ ^ 2 = ∑ j, ‖LinearMap.adjoint T (b j)‖ ^ 2 := by
    calc
      ∑ k, ‖T (b k)‖ ^ 2
          = ∑ k, ∑ j, ‖inner 𝕜 (b j) (T (b k))‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              exact (b.sum_sq_norm_inner_right (T (b k))).symm
      _ = ∑ j, ∑ k, ‖inner 𝕜 (b j) (T (b k))‖ ^ 2 := Finset.sum_comm
      _ = ∑ j, ∑ k, ‖inner 𝕜 (LinearMap.adjoint T (b j)) (b k)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [LinearMap.adjoint_inner_left]
      _ = ∑ j, ∑ k, ‖inner 𝕜 (b k) (LinearMap.adjoint T (b j))‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_inner_symm]
      _ = ∑ j, ‖LinearMap.adjoint T (b j)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            exact b.sum_sq_norm_inner_right (LinearMap.adjoint T (b j))
  have h_sum_zero : ∑ k, RCLike.re (inner 𝕜 (A (b k)) (b k)) = 0 := by
    have h_rw :
        ∑ k, RCLike.re (inner 𝕜 (A (b k)) (b k)) =
          ∑ k, ‖T (b k)‖ ^ 2 - ∑ k, ‖LinearMap.adjoint T (b k)‖ ^ 2 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact re_inner_commutator_eq_norm_sq_sub T (b k)
    rw [h_rw, h_parseval, sub_self]
  have h_sa : A.IsSymmetric := commutator_isSymmetric T
  have h_A_basis : ∀ k, A (b k) = 0 := by
    intro k
    have h_diag : RCLike.re (inner 𝕜 (A (b k)) (b k)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => h_nonneg (b i))).mp h_sum_zero k
        (Finset.mem_univ k)
    exact apply_eq_zero_of_isSymmetric_nonneg_diag_zero A h_sa h_nonneg (b k) h_diag
  have h_A_zero : A = 0 := by
    have h_ext : A.comp LinearMap.id = (0 : V →ₗ[𝕜] V).comp LinearMap.id := by
      apply b.toBasis.ext
      intro k
      simpa using h_A_basis k
    simpa using h_ext
  exact sub_eq_zero.mp h_A_zero

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that on a finite-dimensional inner product space over `ℝ` or `ℂ`, an operator
`T` is normal (`T* T = T T*`) if and only if `‖T v‖ = ‖T* v‖` for all `v`.
-/
theorem normal_iff_norm_eq_adjoint_norm
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    (LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) ↔
      (∀ v : V, ‖T v‖ = ‖LinearMap.adjoint T v‖) := by
  constructor
  · intro h_norm v
    -- Milestone 1: Deduce equality of squared norms from normality.
    have h_sq : ‖T v‖ ^ 2 = ‖LinearMap.adjoint T v‖ ^ 2 := by
      have h_zero :
          RCLike.re (inner 𝕜 ((LinearMap.adjoint T ∘ₗ T - T ∘ₗ LinearMap.adjoint T) v) v) = 0 := by
        simp [h_norm]
      rw [re_inner_commutator_eq_norm_sq_sub] at h_zero
      linarith
    -- Milestone 2: Cancel squares using non-negativity of norms.
    nlinarith [norm_nonneg (T v), norm_nonneg (LinearMap.adjoint T v)]
  · intro h_eq
    exact normal_of_adjoint_norm_le T (fun v => le_of_eq (h_eq v).symm)

/--
Establishes that on a finite-dimensional inner product space over `ℝ` or `ℂ`, an operator
satisfies `‖T v‖ = ‖T* v‖` for all `v` if and only if `‖T* v‖ ≤ ‖T v‖` for all `v`.
-/
theorem norm_eq_adjoint_norm_iff_adjoint_norm_le
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V) :
    (∀ v : V, ‖T v‖ = ‖LinearMap.adjoint T v‖) ↔
      (∀ v : V, ‖LinearMap.adjoint T v‖ ≤ ‖T v‖) := by
  constructor
  · intro h_eq v
    exact le_of_eq (h_eq v).symm
  · intro h_le
    exact (normal_iff_norm_eq_adjoint_norm T).mp (normal_of_adjoint_norm_le T h_le)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the norm-equality characterization is non-vacuously satisfied by the
90-degree rotation `T(x₁, x₂) = (-x₂, x₁)` on `ℝ²`, which is nonzero and normal.
-/
lemma norm_equality_characterization_witness :
    ∃ T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)),
      T ≠ 0 ∧
      LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T ∧
      (∀ v, ‖T v‖ = ‖LinearMap.adjoint T v‖) := by
  let T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun v => (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        (fun i => if i = 0 then -v 1 else v 0)
      map_add' := by
        intro u v
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := by
        intro c v
        ext i
        fin_cases i <;> simp }
  have h_adj :
      LinearMap.adjoint T = -T := by
    apply LinearMap.ext
    intro u
    apply ext_inner_right ℝ
    intro v
    rw [LinearMap.adjoint_inner_left]
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have h_normal : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T := by
    rw [h_adj]
    ext v i
    fin_cases i <;> simp [T]
  refine ⟨T, ?_, h_normal, (normal_iff_norm_eq_adjoint_norm T).mp h_normal⟩
  intro h_zero
  have h_val := congrArg (fun f => f (EuclideanSpace.single 0 1) 1) h_zero
  simp [T] at h_val

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.normal_iff_norm_eq_adjoint_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_iff_norm_eq_adjoint_norm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.norm_eq_adjoint_norm_iff_adjoint_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_eq_adjoint_norm_iff_adjoint_norm_le

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.norm_equality_characterization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_equality_characterization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
