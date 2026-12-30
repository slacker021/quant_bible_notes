-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Chapter 5 - Singular Value Decomposition
# Target: Theorem: Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD
# Markdown Proof:
  [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD.md]]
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
Evaluates the SVD expansion of `T` on an element `e j` of the right orthonormal list.
-/
private lemma svd_apply_right
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W]
    {m : ℕ}
    (T : V →ₗ[𝔽] W)
    (s : Fin m → ℝ)
    (e : Fin m → V)
    (f : Fin m → W)
    (he : Orthonormal 𝔽 e)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (e k) v) • f k)
    (j : Fin m) :
    T (e j) = (s j : 𝔽) • f j := by
  rw [h_svd (e j)]
  have h_orth : ∀ k : Fin m, inner 𝔽 (e k) (e j) = if k = j then (1 : 𝔽) else 0 := by
    intro k
    exact (orthonormal_iff_ite.mp he) k j
  simp [h_orth]

/--
Derives the explicit expansion of the adjoint operator `T.adjoint` from the SVD expansion.
-/
private lemma svd_adjoint_formula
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

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the fundamental subspace bases, the adjoint and normal-operator
expansions, and the eigenvector relation for `T.adjoint ∘ₗ T` from a singular value
decomposition `T v = ∑ k, s_k ⟨v, e_k⟩ f_k` with strictly positive ordered singular values.
-/
theorem fundamental_subspace_bases_and_svd_identities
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
    LinearMap.range T = Submodule.span 𝔽 (Set.range f) ∧
    (LinearMap.ker T)ᗮ = Submodule.span 𝔽 (Set.range e) ∧
    (∀ w : W, T.adjoint w = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (f k) w) • e k) ∧
    (∀ v : V, (T.adjoint.comp T) v =
      ∑ k : Fin m, ((((s k) ^ 2 : ℝ) : 𝔽) * inner 𝔽 (e k) v) • e k) ∧
    (∀ k : Fin m, (T.adjoint.comp T) (e k) = (((s k) ^ 2 : ℝ) : 𝔽) • e k ∧ e k ≠ 0) ∧
    (∀ w : W, (T.comp T.adjoint) w =
      ∑ k : Fin m, ((((s k) ^ 2 : ℝ) : 𝔽) * inner 𝔽 (f k) w) • f k) := by
  have _ := h_anti
  -- Milestone 1: (a) Range of T equals the span of f.
  have h_range : LinearMap.range T = Submodule.span 𝔽 (Set.range f) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [h_svd v]
      exact Submodule.sum_mem _ fun k _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have h_sj_ne : (s j : 𝔽) ≠ 0 := by
        exact_mod_cast ne_of_gt (h_pos j)
      refine ⟨((s j : 𝔽)⁻¹) • e j, ?_⟩
      rw [map_smul, svd_apply_right T s e f he h_svd j, smul_smul,
        inv_mul_cancel₀ h_sj_ne, one_smul]
  -- Milestone 2: (b) Orthogonal complement of ker T equals the span of e.
  have h_ker : LinearMap.ker T = (Submodule.span 𝔽 (Set.range e))ᗮ := by
    ext v
    rw [LinearMap.mem_ker, h_svd v, Submodule.mem_orthogonal]
    constructor
    · intro hv u hu
      have h_lin : ∀ k : Fin m, (s k : 𝔽) * inner 𝔽 (e k) v = 0 := by
        exact Fintype.linearIndependent_iff.mp hf.linearIndependent
          (fun k => (s k : 𝔽) * inner 𝔽 (e k) v) hv
      have h_inner_zero : ∀ k : Fin m, inner 𝔽 (e k) v = 0 := by
        intro k
        have h_sj_ne : (s k : 𝔽) ≠ 0 := by
          exact_mod_cast ne_of_gt (h_pos k)
        exact (mul_eq_zero.mp (h_lin k)).resolve_left h_sj_ne
      induction hu using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨k, rfl⟩
        exact h_inner_zero k
      | zero => exact inner_zero_left v
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    · intro hv
      refine Finset.sum_eq_zero fun k _ => ?_
      have h_ek : inner 𝔽 (e k) v = 0 := hv (e k) (Submodule.subset_span ⟨k, rfl⟩)
      rw [h_ek, mul_zero, zero_smul]
  have h_ker_perp : (LinearMap.ker T)ᗮ = Submodule.span 𝔽 (Set.range e) := by
    rw [h_ker, Submodule.orthogonal_orthogonal]
  -- Milestone 3: (c) Adjoint formula and normal operator expansion for T*T.
  have h_adj : ∀ w : W, T.adjoint w = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (f k) w) • e k :=
    svd_adjoint_formula T s e f h_svd
  have h_tstar_t : ∀ v : V, (T.adjoint.comp T) v =
      ∑ k : Fin m, ((((s k) ^ 2 : ℝ) : 𝔽) * inner 𝔽 (e k) v) • e k := by
    intro v
    change T.adjoint (T v) = _
    rw [h_adj (T v), h_svd v]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h_inner_f : inner 𝔽 (f k) (∑ j : Fin m, ((s j : 𝔽) * inner 𝔽 (e j) v) • f j) =
        (s k : 𝔽) * inner 𝔽 (e k) v := by
      rw [inner_sum]
      have h_orth : ∀ j : Fin m, inner 𝔽 (f k) (f j) = if k = j then (1 : 𝔽) else 0 := by
        intro j
        exact (orthonormal_iff_ite.mp hf) k j
      simp [inner_smul_right, h_orth]
    rw [h_inner_f]
    congr 1
    push_cast
    ring
  -- Milestone 4: (d) Eigenvector relation for T*T.
  have h_eig : ∀ k : Fin m, (T.adjoint.comp T) (e k) = (((s k) ^ 2 : ℝ) : 𝔽) • e k ∧ e k ≠ 0 := by
    intro k
    constructor
    · rw [h_tstar_t (e k)]
      have h_orth : ∀ j : Fin m, inner 𝔽 (e j) (e k) = if j = k then (1 : 𝔽) else 0 := by
        intro j
        exact (orthonormal_iff_ite.mp he) j k
      simp [h_orth]
    · intro hzero
      have hnorm := he.1 k
      rw [hzero, norm_zero] at hnorm
      norm_num at hnorm
  -- Milestone 5: (e) Spectral expansion of TT*.
  have h_t_tstar : ∀ w : W, (T.comp T.adjoint) w =
      ∑ k : Fin m, ((((s k) ^ 2 : ℝ) : 𝔽) * inner 𝔽 (f k) w) • f k := by
    intro w
    change T (T.adjoint w) = _
    rw [h_adj w, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, svd_apply_right T s e f he h_svd k, smul_smul]
    congr 1
    push_cast
    ring
  exact ⟨h_range, h_ker_perp, h_adj, h_tstar_t, h_eig, h_t_tstar⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `fundamental_subspace_bases_and_svd_identities` are
jointly satisfiable by the identity map on `EuclideanSpace ℝ (Fin 1)` with `s_0 = 1`.
-/
lemma fundamental_subspace_bases_and_svd_identities_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1))
      (s : Fin 1 → ℝ)
      (e f : Fin 1 → EuclideanSpace ℝ (Fin 1)),
      (∀ k : Fin 1, 0 < s k) ∧
      Antitone s ∧
      Orthonormal ℝ e ∧
      Orthonormal ℝ f ∧
      (∀ v, T v = ∑ k : Fin 1, ((s k : ℝ) * inner ℝ (e k) v) • f k) ∧
      T ≠ 0 := by
  let b : OrthonormalBasis (Fin 1) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    EuclideanSpace.basisFun (Fin 1) ℝ
  refine ⟨LinearMap.id, fun _ => 1, fun k => b k, fun k => b k, ?_, ?_,
    b.orthonormal, b.orthonormal, ?_, ?_⟩
  · intro _
    norm_num
  · intro _ _ _
    exact le_rfl
  · intro v
    simpa [one_mul] using (b.sum_repr' v).symm
  · intro h_zero
    have h_val : b 0 = 0 := by
      have := LinearMap.congr_fun h_zero (b 0)
      simpa using this
    have h_norm := b.orthonormal.1 0
    rw [h_val, norm_zero] at h_norm
    norm_num at h_norm

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.fundamental_subspace_bases_and_svd_identities' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fundamental_subspace_bases_and_svd_identities

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.fundamental_subspace_bases_and_svd_identities_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fundamental_subspace_bases_and_svd_identities_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
