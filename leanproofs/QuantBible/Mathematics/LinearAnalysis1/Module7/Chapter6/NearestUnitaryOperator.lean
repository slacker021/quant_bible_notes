-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.RCLike.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Chapter 6 (Consequences of Singular Value Decomposition)
# Target: Theorem: Nearest Unitary Operator
# Markdown Proof: [[Proof of Nearest Unitary Operator]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7 (SVD)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  parameterizing the scalar field by `[RCLike 𝕜]` to cover both `ℝ` and `ℂ` simultaneously.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open scoped InnerProductSpace BigOperators

-- Zone 4: Private Algebraic Helper Lemmas
/--
Computes the squared norm of a finite linear combination of orthonormal basis vectors.
-/
private lemma norm_sq_sum_orthonormalBasis
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ} (f : OrthonormalBasis (Fin n) 𝕜 V) (c : Fin n → 𝕜) :
    ‖∑ k : Fin n, c k • f k‖ ^ 2 = ∑ k : Fin n, ‖c k‖ ^ 2 := by
  have h_repr : f.repr.symm (WithLp.toLp 2 c) = ∑ k : Fin n, c k • f k := by
    rw [← f.sum_repr (f.repr.symm (WithLp.toLp 2 c))]
    simp [f.repr.apply_symm_apply]
  calc
    ‖∑ k : Fin n, c k • f k‖ ^ 2
        = ‖f.repr.symm (WithLp.toLp 2 c)‖ ^ 2 := by rw [h_repr]
    _ = ‖WithLp.toLp 2 c‖ ^ 2 := by rw [f.repr.symm.norm_map]
    _ = ∑ k : Fin n, ‖c k‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
For a linear operator `T` on a finite-dimensional real or complex inner product space
with singular value decomposition `T v = ∑ k, ((s k : 𝕜) * ⟪e k, v⟫_𝕜) • f k`, there
exists a unitary operator `S` (represented as `V ≃ₗᵢ[𝕜] V`) that minimizes the operator
norm distance `‖T - E‖` among all unitary operators `E`.
-/
theorem nearest_unitary_operator
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {n : ℕ}
    (T : V →L[𝕜] V)
    (e f : OrthonormalBasis (Fin n) 𝕜 V)
    (s : Fin n → ℝ)
    (h_nonneg : ∀ k : Fin n, 0 ≤ s k)
    (h_svd : ∀ v : V, T v = ∑ k : Fin n, ((s k : 𝕜) * ⟪e k, v⟫_𝕜) • f k) :
    ∃ S : V ≃ₗᵢ[𝕜] V,
      (∀ v : V, S v = ∑ k : Fin n, ⟪e k, v⟫_𝕜 • f k) ∧
      (∀ k : Fin n, |s k - 1| ≤ ‖T - S.toLinearMap.toContinuousLinearMap‖) ∧
      (n = 0 → ‖T - S.toLinearMap.toContinuousLinearMap‖ = 0) ∧
      (0 < n → ∃ j : Fin n, ‖T - S.toLinearMap.toContinuousLinearMap‖ = |s j - 1|) ∧
      (∀ E : V ≃ₗᵢ[𝕜] V,
        ‖T - S.toLinearMap.toContinuousLinearMap‖ ≤
          ‖T - E.toLinearMap.toContinuousLinearMap‖) := by
  -- Milestone 1: Construct the unitary operator S mapping e_k to f_k.
  let S : V ≃ₗᵢ[𝕜] V := e.repr.trans f.repr.symm
  have hS_apply : ∀ v : V, S v = ∑ k : Fin n, ⟪e k, v⟫_𝕜 • f k := by
    intro v
    change f.repr.symm (e.repr v) = ∑ k : Fin n, ⟪e k, v⟫_𝕜 • f k
    rw [← f.sum_repr (f.repr.symm (e.repr v))]
    simp [f.repr.apply_symm_apply, OrthonormalBasis.repr_apply_apply]
  -- Milestone 2: Evaluate (T - S) on an arbitrary vector v and on each basis vector e_k.
  have hTS_apply : ∀ v : V,
      (T - S.toLinearMap.toContinuousLinearMap) v =
        ∑ k : Fin n, (((s k - 1 : ℝ) : 𝕜) * ⟪e k, v⟫_𝕜) • f k := by
    intro v
    calc
      (T - S.toLinearMap.toContinuousLinearMap) v
          = T v - S v := rfl
      _ = (∑ k : Fin n, ((s k : 𝕜) * ⟪e k, v⟫_𝕜) • f k) -
            (∑ k : Fin n, ⟪e k, v⟫_𝕜 • f k) := by rw [h_svd v, hS_apply v]
      _ = ∑ k : Fin n, (((s k : 𝕜) * ⟪e k, v⟫_𝕜) • f k - ⟪e k, v⟫_𝕜 • f k) := by
            rw [Finset.sum_sub_distrib]
      _ = ∑ k : Fin n, (((s k - 1 : ℝ) : 𝕜) * ⟪e k, v⟫_𝕜) • f k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← sub_smul]
            congr 1
            push_cast
            ring
  have hT_basis : ∀ k : Fin n, T (e k) = (s k : 𝕜) • f k := by
    intro k
    rw [h_svd (e k)]
    rw [Finset.sum_eq_single k]
    · simp [e.orthonormal.1 k]
    · intro i _ hik
      have h_orth : ⟪e i, e k⟫_𝕜 = 0 := e.orthonormal.2 hik
      simp [h_orth]
    · intro h_abs
      exact absurd (Finset.mem_univ k) h_abs
  have hTS_basis : ∀ k : Fin n,
      (T - S.toLinearMap.toContinuousLinearMap) (e k) =
        ((s k - 1 : ℝ) : 𝕜) • f k := by
    intro k
    rw [hTS_apply (e k)]
    rw [Finset.sum_eq_single k]
    · simp [e.orthonormal.1 k]
    · intro i _ hik
      have h_orth : ⟪e i, e k⟫_𝕜 = 0 := e.orthonormal.2 hik
      simp [h_orth]
    · intro h_abs
      exact absurd (Finset.mem_univ k) h_abs
  -- Milestone 3: Establish the lower bound |s_k - 1| ≤ ‖T - S‖ for every index k.
  have h_lb : ∀ k : Fin n, |s k - 1| ≤ ‖T - S.toLinearMap.toContinuousLinearMap‖ := by
    intro k
    have h_op := ContinuousLinearMap.le_opNorm (T - S.toLinearMap.toContinuousLinearMap) (e k)
    rw [e.orthonormal.1 k, mul_one, hTS_basis k, norm_smul, f.orthonormal.1 k, mul_one] at h_op
    have h_norm_eq : ‖((s k - 1 : ℝ) : 𝕜)‖ = |s k - 1| := by
      rw [RCLike.norm_ofReal]
    rwa [h_norm_eq] at h_op
  -- Milestone 4: Handle the boundary case n = 0 and the general case n > 0.
  refine ⟨S, hS_apply, h_lb, ?_, ?_, ?_⟩
  · intro hn
    subst hn
    refine le_antisymm ?_ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => ?_
    rw [hTS_apply v]
    simp
  · intro hn
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun k => |s k - 1|) hne
    refine ⟨j, le_antisymm ?_ (h_lb j)⟩
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
    have h_sq :
        ‖(T - S.toLinearMap.toContinuousLinearMap) v‖ ^ 2 ≤
          (|s j - 1| * ‖v‖) ^ 2 := by
      rw [hTS_apply v, norm_sq_sum_orthonormalBasis f]
      calc
        ∑ k : Fin n, ‖((s k - 1 : ℝ) : 𝕜) * ⟪e k, v⟫_𝕜‖ ^ 2
            = ∑ k : Fin n, |s k - 1| ^ 2 * ‖⟪e k, v⟫_𝕜‖ ^ 2 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [norm_mul, RCLike.norm_ofReal, mul_pow]
        _ ≤ ∑ k : Fin n, |s j - 1| ^ 2 * ‖⟪e k, v⟫_𝕜‖ ^ 2 := by
                refine Finset.sum_le_sum fun k _ => ?_
                exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (abs_nonneg _) (hj k (Finset.mem_univ k)) 2) (sq_nonneg _)
        _ = |s j - 1| ^ 2 * ∑ k : Fin n, ‖⟪e k, v⟫_𝕜‖ ^ 2 := by
                rw [Finset.mul_sum]
        _ = |s j - 1| ^ 2 * ‖v‖ ^ 2 := by
                have h_parseval : ∑ k : Fin n, ‖⟪e k, v⟫_𝕜‖ ^ 2 = ‖v‖ ^ 2 := by
                  rw [← e.repr.norm_map v, EuclideanSpace.norm_sq_eq]
                  simp [OrthonormalBasis.repr_apply_apply]
                rw [h_parseval]
        _ = (|s j - 1| * ‖v‖) ^ 2 := by ring
    exact le_of_sq_le_sq h_sq (mul_nonneg (abs_nonneg _) (norm_nonneg v))
  · -- Milestone 5: Optimality among all unitary operators E via the reverse triangle inequality.
    intro E
    by_cases hn : n = 0
    · subst hn
      have h_zero : ‖T - S.toLinearMap.toContinuousLinearMap‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun v => ?_
        rw [hTS_apply v]
        simp
      rw [h_zero]
      exact norm_nonneg _
    · have h_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, h_pos⟩, Finset.mem_univ _⟩
      obtain ⟨j, _, hj⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun k => |s k - 1|) hne
      have h_norm_TS : ‖T - S.toLinearMap.toContinuousLinearMap‖ ≤ |s j - 1| := by
        refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v => ?_
        have h_sq :
            ‖(T - S.toLinearMap.toContinuousLinearMap) v‖ ^ 2 ≤
              (|s j - 1| * ‖v‖) ^ 2 := by
          rw [hTS_apply v, norm_sq_sum_orthonormalBasis f]
          calc
            ∑ k : Fin n, ‖((s k - 1 : ℝ) : 𝕜) * ⟪e k, v⟫_𝕜‖ ^ 2
                = ∑ k : Fin n, |s k - 1| ^ 2 * ‖⟪e k, v⟫_𝕜‖ ^ 2 := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    rw [norm_mul, RCLike.norm_ofReal, mul_pow]
            _ ≤ ∑ k : Fin n, |s j - 1| ^ 2 * ‖⟪e k, v⟫_𝕜‖ ^ 2 := by
                    refine Finset.sum_le_sum fun k _ => ?_
                    exact mul_le_mul_of_nonneg_right
                      (pow_le_pow_left₀ (abs_nonneg _) (hj k (Finset.mem_univ k)) 2) (sq_nonneg _)
            _ = |s j - 1| ^ 2 * ∑ k : Fin n, ‖⟪e k, v⟫_𝕜‖ ^ 2 := by
                    rw [Finset.mul_sum]
            _ = |s j - 1| ^ 2 * ‖v‖ ^ 2 := by
                    have h_parseval : ∑ k : Fin n, ‖⟪e k, v⟫_𝕜‖ ^ 2 = ‖v‖ ^ 2 := by
                      rw [← e.repr.norm_map v, EuclideanSpace.norm_sq_eq]
                      simp [OrthonormalBasis.repr_apply_apply]
                    rw [h_parseval]
            _ = (|s j - 1| * ‖v‖) ^ 2 := by ring
        exact le_of_sq_le_sq h_sq (mul_nonneg (abs_nonneg _) (norm_nonneg v))
      have h_Tej : ‖T (e j)‖ = s j := by
        rw [hT_basis j, norm_smul, f.orthonormal.1 j, mul_one, RCLike.norm_ofReal,
          abs_of_nonneg (h_nonneg j)]
      have h_Eej : ‖E (e j)‖ = 1 := by
        rw [E.norm_map, e.orthonormal.1 j]
      have h_rev_tri : |s j - 1| ≤ ‖T (e j) - E (e j)‖ := by
        rw [← h_Tej, ← h_Eej]
        exact abs_norm_sub_norm_le (T (e j)) (E (e j))
      have h_op_E : ‖T (e j) - E (e j)‖ ≤ ‖T - E.toLinearMap.toContinuousLinearMap‖ := by
        have h := ContinuousLinearMap.le_opNorm (T - E.toLinearMap.toContinuousLinearMap) (e j)
        rw [e.orthonormal.1 j, mul_one] at h
        exact h
      exact le_trans h_norm_TS (le_trans h_rev_tri h_op_E)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `nearest_unitary_operator` are jointly satisfiable
by the diagonal operator `T(x₁, x₂) = (3 x₁, (1/2) x₂)` on `ℝ²`, with strictly positive
distinct singular values `s = ![3, 1/2]` and orthonormal bases equal to the standard basis.
-/
lemma nearest_unitary_operator_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (e f : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (s : Fin 2 → ℝ),
      (∀ k : Fin 2, 0 ≤ s k) ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        T v = ∑ k : Fin 2, ((s k : ℝ) * ⟪e k, v⟫_ℝ) • f k) ∧
      s 0 ≠ s 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let s : Fin 2 → ℝ := ![3, 1 / 2]
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (LinearMap.toContinuousLinearMap
      { toFun := fun v => ∑ k : Fin 2, ((s k : ℝ) * ⟪b k, v⟫_ℝ) • b k
        map_add' := by
          intro x y
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_add_right, mul_add, add_smul]
        map_smul' := by
          intro c x
          simp only [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_smul_right, smul_smul]
          congr 1
          ring })
  refine ⟨T, b, b, s, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [s]
  · intro v
    rfl
  · norm_num [s]

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.nearest_unitary_operator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearest_unitary_operator

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.nearest_unitary_operator_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nearest_unitary_operator_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
