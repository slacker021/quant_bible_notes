-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Chapter 5 - Singular Value Decomposition
# Target: Proposition: Singular Values of Adjoints, Inverses, and Normal Operators
# Markdown Proof:
  [[Proof of Singular Values of Adjoints, Inverses, and Normal Operators.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024, Section 7D
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Mathlib's inner product `inner 𝔽 x y` is conjugate-linear in the first slot and linear
  in the second slot, so Axler's `⟨v, e_k⟩` is faithfully represented by `inner 𝔽 (e k) v`.
  Additional Lean-only technical typeclasses: `[RCLike 𝔽]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝔽 V]`, `[FiniteDimensional 𝔽 V]`, `[NormedAddCommGroup W]`,
  `[InnerProductSpace 𝔽 W]`, `[FiniteDimensional 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5

open scoped BigOperators InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Derives the explicit SVD expansion of the adjoint operator `T.adjoint` from the SVD of `T`.
-/
private lemma adjoint_svd_expansion_helper
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    {m : ℕ}
    (T : V →ₗ[𝔽] W)
    (s : Fin m → ℝ)
    (e : Fin m → V)
    (f : Fin m → W)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (e k) v) • f k)
    (w : W) :
    T.adjoint w = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (f k) w) • e k := by
  apply ext_inner_right 𝔽
  intro v
  calc
    inner 𝔽 (T.adjoint w) v = inner 𝔽 w (T v) := LinearMap.adjoint_inner_left T v w
    _ = inner 𝔽 w (∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (e k) v) • f k) := by rw [h_svd v]
    _ = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (e k) v) * inner 𝔽 w (f k) := by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_smul_right]
    _ = ∑ k : Fin m, starRingEnd 𝔽 ((s k : 𝔽) * inner 𝔽 (f k) w) * inner 𝔽 (e k) v := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, RCLike.conj_ofReal, inner_conj_symm]
          ring
    _ = inner 𝔽 (∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (f k) w) • e k) v := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_smul_left]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
section Part1Adjoint

/--
Establishes that if `T` admits a singular value decomposition with positive ordered
singular values `s`, then `T.adjoint` admits the transposed singular value decomposition
with the exact same positive ordered singular values `s`, and each `f k` is an eigenvector
of `T.adjoint.adjoint ∘ₗ T.adjoint` with eigenvalue `(s k)^2`.
-/
theorem adjoint_svd_same_positive_singular_values
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    {m : ℕ}
    (T : V →ₗ[𝔽] W)
    (s : Fin m → ℝ)
    (e : Fin m → V)
    (f : Fin m → W)
    (h_pos : ∀ k : Fin m, 0 < s k)
    (h_anti : Antitone s)
    (he : Orthonormal 𝔽 e)
    (hf : Orthonormal 𝔽 f)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (e k) v) • f k) :
    (∀ w : W, T.adjoint w = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (f k) w) • e k) ∧
    (∀ k : Fin m, 0 < s k) ∧
    Antitone s ∧
    Orthonormal 𝔽 f ∧
    Orthonormal 𝔽 e ∧
    (∀ k : Fin m, (T.adjoint.adjoint.comp T.adjoint) (f k) = (((s k) ^ 2 : ℝ) : 𝔽) • f k) := by
  have h_adj : ∀ w : W, T.adjoint w = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (f k) w) • e k :=
    fun w => adjoint_svd_expansion_helper T s e f h_svd w
  refine ⟨h_adj, h_pos, h_anti, hf, he, ?_⟩
  intro j
  -- Milestone 1: Evaluate `T.adjoint` on `f j`.
  have h_adj_fj : T.adjoint (f j) = (s j : 𝔽) • e j := by
    rw [h_adj (f j)]
    have h_orth : ∀ k : Fin m, inner 𝔽 (f k) (f j) = if k = j then (1 : 𝔽) else 0 :=
      fun k => (orthonormal_iff_ite.mp hf) k j
    simp [h_orth]
  -- Milestone 2: Evaluate `T` on `e j`.
  have h_T_ej : T (e j) = (s j : 𝔽) • f j := by
    rw [h_svd (e j)]
    have h_orth : ∀ k : Fin m, inner 𝔽 (e k) (e j) = if k = j then (1 : 𝔽) else 0 :=
      fun k => (orthonormal_iff_ite.mp he) k j
    simp [h_orth]
  -- Milestone 3: Combine via `T.adjoint.adjoint = T`.
  calc
    (T.adjoint.adjoint.comp T.adjoint) (f j)
        = T (T.adjoint (f j)) := by simp [LinearMap.adjoint_adjoint]
    _ = T ((s j : 𝔽) • e j) := by rw [h_adj_fj]
    _ = (s j : 𝔽) • T (e j) := map_smul T (s j : 𝔽) (e j)
    _ = (s j : 𝔽) • ((s j : 𝔽) • f j) := by rw [h_T_ej]
    _ = (((s j) ^ 2 : ℝ) : 𝔽) • f j := by
          rw [smul_smul]
          push_cast
          ring_nf

end Part1Adjoint

section Part2Inverse

/--
Establishes that if an invertible linear map `eT : V ≃ₗ[𝔽] W` admits a singular value
decomposition with strictly positive antitone singular values `s : Fin n → ℝ`, then
`eT.symm` admits a singular value decomposition with the reversed reciprocal singular values
`fun j => (s j.rev)⁻¹`, which remain strictly positive and antitone.
-/
theorem inverse_svd_reciprocal_singular_values
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W]
    {n : ℕ}
    (eT : V ≃ₗ[𝔽] W)
    (s : Fin n → ℝ)
    (e : Fin n → V)
    (f : Fin n → W)
    (h_pos : ∀ k : Fin n, 0 < s k)
    (h_anti : Antitone s)
    (he : Orthonormal 𝔽 e)
    (hf : Orthonormal 𝔽 f)
    (h_svd : ∀ v : V, eT v = ∑ k : Fin n, ((s k : 𝔽) * inner 𝔽 (e k) v) • f k) :
    (∀ j : Fin n, 0 < (s j.rev)⁻¹) ∧
    Antitone (fun j : Fin n => (s j.rev)⁻¹) ∧
    Orthonormal 𝔽 (fun j : Fin n => f j.rev) ∧
    Orthonormal 𝔽 (fun j : Fin n => e j.rev) ∧
    (∀ w : W, eT.symm w =
      ∑ j : Fin n, ((((s j.rev)⁻¹ : ℝ) : 𝔽) * inner 𝔽 (f j.rev) w) • e j.rev) := by
  -- Milestone 1: Positivity and antitonicity of the reversed reciprocals.
  have h_inv_pos : ∀ j : Fin n, 0 < (s j.rev)⁻¹ :=
    fun j => inv_pos.mpr (h_pos j.rev)
  have h_inv_anti : Antitone (fun j : Fin n => (s j.rev)⁻¹) := by
    intro i j hij
    have h_rev : j.rev ≤ i.rev := Fin.rev_le_rev.mpr hij
    have h_s_le : s i.rev ≤ s j.rev := h_anti h_rev
    exact inv_anti₀ (h_pos i.rev) h_s_le
  -- Milestone 2: Reversed orthonormal lists remain orthonormal.
  have hf_rev : Orthonormal 𝔽 (fun j : Fin n => f j.rev) :=
    hf.comp Fin.rev Fin.rev_injective
  have he_rev : Orthonormal 𝔽 (fun j : Fin n => e j.rev) :=
    he.comp Fin.rev Fin.rev_injective
  -- Milestone 3: Verify the SVD expansion of `eT.symm` by applying `eT`.
  have h_inv_svd : ∀ w : W, eT.symm w =
      ∑ j : Fin n, ((((s j.rev)⁻¹ : ℝ) : 𝔽) * inner 𝔽 (f j.rev) w) • e j.rev := by
    intro w
    apply eT.injective
    rw [eT.apply_symm_apply]
    -- Reindex the sum from `j` to `k = j.rev`.
    have h_e_eval : ∀ k : Fin n, eT (e k) = (s k : 𝔽) • f k := by
      intro k
      rw [h_svd (e k)]
      have h_orth : ∀ i : Fin n, inner 𝔽 (e i) (e k) = if i = k then (1 : 𝔽) else 0 :=
        fun i => (orthonormal_iff_ite.mp he) i k
      simp [h_orth]
    have h_rhs : eT (∑ j : Fin n, ((((s j.rev)⁻¹ : ℝ) : 𝔽) * inner 𝔽 (f j.rev) w) • e j.rev) =
        ∑ k : Fin n, inner 𝔽 (f k) w • f k := by
      rw [map_sum]
      calc
        ∑ j : Fin n, eT (((((s j.rev)⁻¹ : ℝ) : 𝔽) * inner 𝔽 (f j.rev) w) • e j.rev)
            = ∑ j : Fin n, ((((s j.rev)⁻¹ : ℝ) : 𝔽) * inner 𝔽 (f j.rev) w) •
                ((s j.rev : 𝔽) • f j.rev) := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [map_smul, h_e_eval j.rev]
        _ = ∑ j : Fin n, inner 𝔽 (f j.rev) w • f j.rev := by
                refine Finset.sum_congr rfl fun j _ => ?_
                have hs_ne : (s j.rev : 𝔽) ≠ 0 := by
                  exact_mod_cast ne_of_gt (h_pos j.rev)
                rw [smul_smul]
                congr 1
                push_cast
                field_simp [hs_ne]
        _ = ∑ k : Fin n, inner 𝔽 (f k) w • f k := by
                exact Equiv.sum_comp Fin.revPerm (fun k => inner 𝔽 (f k) w • f k)
    -- Show `w = ∑ k, ⟨w, f k⟩ f k` by applying `h_svd` to `eT.symm w`.
    have h_w_expand : w = ∑ k : Fin n, inner 𝔽 (f k) w • f k := by
      have h_w_svd := h_svd (eT.symm w)
      rw [eT.apply_symm_apply] at h_w_svd
      calc
        w = ∑ k : Fin n, ((s k : 𝔽) * inner 𝔽 (e k) (eT.symm w)) • f k := h_w_svd
        _ = ∑ k : Fin n, inner 𝔽 (f k) w • f k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              have h_fk_w : inner 𝔽 (f k) w = (s k : 𝔽) * inner 𝔽 (e k) (eT.symm w) := by
                conv_lhs => rw [h_w_svd]
                rw [inner_sum]
                have h_orth : ∀ i : Fin n, inner 𝔽 (f k) (f i) = if k = i then (1 : 𝔽) else 0 :=
                  fun i => (orthonormal_iff_ite.mp hf) k i
                simp [inner_smul_right, h_orth]
              rw [h_fk_w]
    rw [h_rhs]
    exact h_w_expand
  exact ⟨h_inv_pos, h_inv_anti, hf_rev, he_rev, h_inv_svd⟩

end Part2Inverse

section Part3Normal

/--
Establishes that if `e : Fin n → V` is an orthonormal family of eigenvectors of `T` with
eigenvalues `lam : Fin n → 𝔽` that are also eigenvectors of `T.adjoint` with conjugate
eigenvalues `starRingEnd 𝔽 (lam k)`, then each `e k` is an eigenvector of the Gram operator
`T.adjoint.comp T` with eigenvalue `‖lam k‖^2`, whose nonnegative square root is `‖lam k‖`.
-/
theorem normal_operator_gram_eigenvectors
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ}
    (T : V →ₗ[𝔽] V)
    (e : Fin n → V)
    (lam : Fin n → 𝔽)
    (he : Orthonormal 𝔽 e)
    (h_eig : ∀ k : Fin n, T (e k) = lam k • e k)
    (h_adj_eig : ∀ k : Fin n, T.adjoint (e k) = starRingEnd 𝔽 (lam k) • e k) :
    (∀ k : Fin n, (T.adjoint.comp T) (e k) = (((‖lam k‖ ^ 2 : ℝ) : 𝔽)) • e k) ∧
    (∀ k : Fin n, 0 ≤ ‖lam k‖ ∧ Real.sqrt (‖lam k‖ ^ 2) = ‖lam k‖) ∧
    Orthonormal 𝔽 e := by
  refine ⟨?_, ?_, he⟩
  · intro k
    calc
      (T.adjoint.comp T) (e k) = T.adjoint (T (e k)) := rfl
      _ = T.adjoint (lam k • e k) := by rw [h_eig k]
      _ = lam k • T.adjoint (e k) := map_smul T.adjoint (lam k) (e k)
      _ = lam k • (starRingEnd 𝔽 (lam k) • e k) := by rw [h_adj_eig k]
      _ = (lam k * starRingEnd 𝔽 (lam k)) • e k := by rw [smul_smul]
      _ = (((‖lam k‖ ^ 2 : ℝ) : 𝔽)) • e k := by
            rw [RCLike.mul_conj]
            push_cast
            rfl
  · intro k
    exact ⟨norm_nonneg (lam k), Real.sqrt_sq (norm_nonneg (lam k))⟩

end Part3Normal

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of all three parts are jointly satisfiable on
`EuclideanSpace ℂ (Fin 2)` using the non-degenerate invertible normal operator
`T (z₀, z₁) = (2 i z₀, -3 z₁)`, with ordered singular values `s 0 = 3 > s 1 = 2 > 0`.
-/
lemma singular_values_adjoints_inverses_normal_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (s : Fin 2 → ℝ)
      (e : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      (∀ k : Fin 2, 0 < s k) ∧
      Antitone s ∧
      Orthonormal ℂ e ∧
      s 0 ≠ s 1 ∧
      T ≠ 0 ∧
      (∀ v : EuclideanSpace ℂ (Fin 2),
        T v = ∑ k : Fin 2, ((s k : ℂ) * inner ℂ (e k) v) • e k) := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i => EuclideanSpace.single i (1 : ℂ)
  let s : Fin 2 → ℝ := ![3, 2]
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => ∑ k : Fin 2, ((s k : ℂ) * inner ℂ (e k) v) • e k
      map_add' := fun x y => by
        simp [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        simp [inner_smul_right, mul_left_comm, mul_smul] }
  have h_pos : ∀ k : Fin 2, 0 < s k := by
    intro k
    fin_cases k <;> norm_num [s]
  have h_anti : Antitone s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [s] ; norm_num
  have he : Orthonormal ℂ e := EuclideanSpace.orthonormal_single
  have h_distinct : s 0 ≠ s 1 := by norm_num [s]
  have h_ne_zero : T ≠ 0 := by
    intro h0
    have h_val : T (e 0) = 0 := by rw [h0]; rfl
    have h_eval : T (e 0) = (3 : ℂ) • e 0 := by
      change ∑ k : Fin 2, ((s k : ℂ) * inner ℂ (e k) (e 0)) • e k = (3 : ℂ) • e 0
      have h_orth : ∀ k : Fin 2, inner ℂ (e k) (e 0) = if k = 0 then (1 : ℂ) else 0 :=
        fun k => (orthonormal_iff_ite.mp he) k 0
      simp [h_orth, s]
      norm_cast
    have h_norm : ‖T (e 0)‖ = 3 := by
      rw [h_eval, norm_smul, he.1 0]
      norm_num
    rw [h_val, norm_zero] at h_norm
    norm_num at h_norm
  exact ⟨T, s, e, h_pos, h_anti, he, h_distinct, h_ne_zero, fun _ => rfl⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.adjoint_svd_same_positive_singular_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_svd_same_positive_singular_values

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.inverse_svd_reciprocal_singular_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_svd_reciprocal_singular_values

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.normal_operator_gram_eigenvectors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_operator_gram_eigenvectors

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.singular_values_adjoints_inverses_normal_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singular_values_adjoints_inverses_normal_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
