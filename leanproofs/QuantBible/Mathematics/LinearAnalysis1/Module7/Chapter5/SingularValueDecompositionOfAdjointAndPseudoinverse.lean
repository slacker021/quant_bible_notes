-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.FundamentalSubspaceBasesAndSingularValueUniqueness

/-!
# Volume: Linear Analysis 1
# Chapter: Chapter 5 - Singular Value Decomposition
# Target: Theorem: Singular Value Decomposition of the Adjoint and the Pseudoinverse
# Markdown Proof:
  [[Proof of Singular Value Decomposition of the Adjoint and the Pseudoinverse.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024, Section 7D
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Mathlib's inner product `inner 𝔽 x y` is conjugate-linear in the first slot and linear
  in the second slot, so Axler's `⟨v, e_k⟩` is faithfully represented by `inner 𝔽 (e k) v`.
  The pseudoinverse `T_pinv` (resp. `T_adj_pinv`) is characterized atomically by mapping
  into `(LinearMap.ker T)ᗮ` (resp. `(LinearMap.ker T.adjoint)ᗮ`) and satisfying
  `T (T_pinv w) = (LinearMap.range T).orthogonalProjection w` (resp. for `T.adjoint`).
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
Shows that a vector in `(LinearMap.ker T)ᗮ` is uniquely determined by its image under `T`.
-/
private lemma eq_of_mem_ker_orth_of_map_eq
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W]
    (T : V →ₗ[𝔽] W)
    {u v : V}
    (hu : u ∈ (LinearMap.ker T)ᗮ)
    (hv : v ∈ (LinearMap.ker T)ᗮ)
    (h_eq : T u = T v) :
    u = v := by
  have h_sub_ker : u - v ∈ LinearMap.ker T := by
    rw [LinearMap.mem_ker, map_sub, h_eq, sub_self]
  have h_sub_orth : u - v ∈ (LinearMap.ker T)ᗮ := Submodule.sub_mem _ hu hv
  have h_inner_zero : inner 𝔽 (u - v) (u - v) = 0 := h_sub_orth (u - v) h_sub_ker
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h_inner_zero)

/--
Computes the orthogonal projection onto a submodule `S` equal to
`Submodule.span 𝔽 (Set.range f)` for an orthonormal family `f`.
-/
private lemma orthogonalProjection_eq_span_orthonormal
    {𝔽 : Type*} [RCLike 𝔽]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    {m : ℕ}
    (S : Submodule 𝔽 W)
    (f : Fin m → W)
    (hS : S = Submodule.span 𝔽 (Set.range f))
    (hf : Orthonormal 𝔽 f)
    (w : W) :
    (S.orthogonalProjectionOnto w : W) =
      ∑ k : Fin m, inner 𝔽 (f k) w • f k := by
  set p : W := ∑ k : Fin m, inner 𝔽 (f k) w • f k
  have hp_mem : p ∈ S := by
    rw [hS]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have h_sub_orth : w - p ∈ Sᗮ := by
    rw [hS, Submodule.mem_orthogonal]
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨j, rfl⟩
      have h_orth : ∀ k : Fin m, inner 𝔽 (f j) (f k) = if j = k then (1 : 𝔽) else 0 :=
        fun k => (orthonormal_iff_ite.mp hf) j k
      rw [inner_sub_right]
      have h_p : inner 𝔽 (f j) p = inner 𝔽 (f j) w := by
        simp [p, inner_sum, inner_smul_right, h_orth]
      rw [h_p, sub_self]
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have h_q_mem : (S.orthogonalProjectionOnto w : W) ∈ S := (S.orthogonalProjectionOnto w).property
  have h_q_orth : w - (S.orthogonalProjectionOnto w : W) ∈ Sᗮ := by
    rw [S.coe_orthogonalProjectionOnto_apply w]
    exact S.sub_starProjection_mem_orthogonal w
  have h_diff_mem : (S.orthogonalProjectionOnto w : W) - p ∈ S := Submodule.sub_mem _ h_q_mem hp_mem
  have h_diff_orth : (S.orthogonalProjectionOnto w : W) - p ∈ Sᗮ := by
    have h_eq : (S.orthogonalProjectionOnto w : W) - p =
        (w - p) - (w - (S.orthogonalProjectionOnto w : W)) := by abel
    rw [h_eq]
    exact Submodule.sub_mem _ h_sub_orth h_q_orth
  have h_zero : inner 𝔽 ((S.orthogonalProjectionOnto w : W) - p)
      ((S.orthogonalProjectionOnto w : W) - p) = 0 :=
    h_diff_orth _ h_diff_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h_zero)

/--
Establishes the SVD expansion of the pseudoinverse from an SVD expansion of `T`.
-/
private lemma svd_pinv_formula
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    {m : ℕ}
    (T : V →ₗ[𝔽] W)
    (T_pinv : W →ₗ[𝔽] V)
    (s : Fin m → ℝ)
    (e : Fin m → V)
    (f : Fin m → W)
    (h_pos : ∀ k : Fin m, 0 < s k)
    (h_anti : Antitone s)
    (he : Orthonormal 𝔽 e)
    (hf : Orthonormal 𝔽 f)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (e k) v) • f k)
    (h_pinv_orth : ∀ w : W, T_pinv w ∈ (LinearMap.ker T)ᗮ)
    (h_pinv_proj : ∀ w : W, T (T_pinv w) = ((LinearMap.range T).orthogonalProjectionOnto w : W))
    (w : W) :
    T_pinv w = ∑ k : Fin m, (((s k)⁻¹ : 𝔽) * inner 𝔽 (f k) w) • e k := by
  have h_sub := fundamental_subspace_bases_and_svd_identities T s e f h_pos h_anti he hf h_svd
  have h_range : LinearMap.range T = Submodule.span 𝔽 (Set.range f) := h_sub.1
  have h_ker_orth : (LinearMap.ker T)ᗮ = Submodule.span 𝔽 (Set.range e) := h_sub.2.1
  set v : V := ∑ k : Fin m, (((s k)⁻¹ : 𝔽) * inner 𝔽 (f k) w) • e k
  have hv_mem : v ∈ (LinearMap.ker T)ᗮ := by
    rw [h_ker_orth]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have h_Tv : T v = ((LinearMap.range T).orthogonalProjectionOnto w : W) := by
    rw [h_svd v, orthogonalProjection_eq_span_orthonormal (LinearMap.range T) f h_range hf w]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h_orth : ∀ k : Fin m, inner 𝔽 (e j) (e k) = if j = k then (1 : 𝔽) else 0 :=
      fun k => (orthonormal_iff_ite.mp he) j k
    have h_inner_v : inner 𝔽 (e j) v = ((s j)⁻¹ : 𝔽) * inner 𝔽 (f j) w := by
      simp [v, inner_sum, inner_smul_right, h_orth]
    have h_sj_ne : (s j : 𝔽) ≠ 0 := by
      exact_mod_cast (ne_of_gt (h_pos j))
    rw [h_inner_v]
    congr 1
    field_simp [h_sj_ne]
  exact eq_of_mem_ker_orth_of_map_eq T (h_pinv_orth w) hv_mem ((h_pinv_proj w).trans h_Tv.symm)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the singular value decomposition of the adjoint `T.adjoint`, the singular
value decomposition of the pseudoinverse `T_pinv`, and the commutation identity
`T_adj_pinv = T_pinv.adjoint`.
-/
theorem svd_of_adjoint_and_pseudoinverse
    {𝔽 : Type*} [RCLike 𝔽]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝔽 W] [FiniteDimensional 𝔽 W]
    {m : ℕ}
    (T : V →ₗ[𝔽] W)
    (T_pinv : W →ₗ[𝔽] V)
    (T_adj_pinv : V →ₗ[𝔽] W)
    (s : Fin m → ℝ)
    (e : Fin m → V)
    (f : Fin m → W)
    (h_pos : ∀ k : Fin m, 0 < s k)
    (h_anti : Antitone s)
    (he : Orthonormal 𝔽 e)
    (hf : Orthonormal 𝔽 f)
    (h_svd : ∀ v : V, T v = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (e k) v) • f k)
    (h_pinv_orth : ∀ w : W, T_pinv w ∈ (LinearMap.ker T)ᗮ)
    (h_pinv_proj : ∀ w : W, T (T_pinv w) = ((LinearMap.range T).orthogonalProjectionOnto w : W))
    (h_adj_pinv_orth : ∀ v : V, T_adj_pinv v ∈ (LinearMap.ker T.adjoint)ᗮ)
    (h_adj_pinv_proj : ∀ v : V,
      T.adjoint (T_adj_pinv v) = ((LinearMap.range T.adjoint).orthogonalProjectionOnto v : V)) :
    (∀ w : W, T.adjoint w = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (f k) w) • e k) ∧
    (∀ w : W, T_pinv w = ∑ k : Fin m, (((s k)⁻¹ : 𝔽) * inner 𝔽 (f k) w) • e k) ∧
    T_adj_pinv = T_pinv.adjoint := by
  -- Milestone 1: SVD of the adjoint from the fundamental subspace theorem.
  have h_adj_svd : ∀ w : W, T.adjoint w = ∑ k : Fin m, ((s k : 𝔽) * inner 𝔽 (f k) w) • e k :=
    (fundamental_subspace_bases_and_svd_identities T s e f h_pos h_anti he hf h_svd).2.2.1
  -- Milestone 2: SVD of the pseudoinverse `T_pinv`.
  have h_pinv_svd : ∀ w : W, T_pinv w = ∑ k : Fin m, (((s k)⁻¹ : 𝔽) * inner 𝔽 (f k) w) • e k :=
    fun w => svd_pinv_formula T T_pinv s e f h_pos h_anti he hf h_svd h_pinv_orth h_pinv_proj w
  -- Milestone 3: Commutation of adjoint and pseudoinverse via uniqueness of the adjoint.
  have h_adj_pinv_svd : ∀ v : V,
      T_adj_pinv v = ∑ k : Fin m, (((s k)⁻¹ : 𝔽) * inner 𝔽 (e k) v) • f k :=
    fun v => svd_pinv_formula T.adjoint T_adj_pinv s f e h_pos h_anti hf he h_adj_svd
      h_adj_pinv_orth h_adj_pinv_proj v
  have h_comm : T_adj_pinv = T_pinv.adjoint := by
    ext v
    apply ext_inner_left 𝔽
    intro w
    calc
      inner 𝔽 w (T_adj_pinv v)
          = inner 𝔽 w (∑ k : Fin m, (((s k)⁻¹ : 𝔽) * inner 𝔽 (e k) v) • f k) := by
              rw [h_adj_pinv_svd v]
      _ = ∑ k : Fin m, (((s k)⁻¹ : 𝔽) * inner 𝔽 (e k) v) * inner 𝔽 w (f k) := by
              rw [inner_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [inner_smul_right]
      _ = ∑ k : Fin m, starRingEnd 𝔽 (((s k)⁻¹ : 𝔽) * inner 𝔽 (f k) w) * inner 𝔽 (e k) v := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [map_mul, RCLike.conj_inv, RCLike.conj_ofReal, inner_conj_symm]
              ring
      _ = inner 𝔽 (∑ k : Fin m, (((s k)⁻¹ : 𝔽) * inner 𝔽 (f k) w) • e k) v := by
              rw [sum_inner]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [inner_smul_left]
      _ = inner 𝔽 (T_pinv w) v := by rw [← h_pinv_svd w]
      _ = inner 𝔽 w (T_pinv.adjoint v) := (LinearMap.adjoint_inner_right T_pinv w v).symm
  exact ⟨h_adj_svd, h_pinv_svd, h_comm⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `svd_of_adjoint_and_pseudoinverse` are jointly
satisfiable by a nonzero rank-1 operator on `EuclideanSpace ℝ (Fin 2)` with singular
value `2`.
-/
lemma svd_of_adjoint_and_pseudoinverse_witness :
    ∃ (T T_pinv T_adj_pinv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : Fin 1 → ℝ)
      (e f : Fin 1 → EuclideanSpace ℝ (Fin 2)),
      (∀ k : Fin 1, 0 < s k) ∧
      Antitone s ∧
      Orthonormal ℝ e ∧
      Orthonormal ℝ f ∧
      (∀ v, T v = ∑ k : Fin 1, ((s k : ℝ) * inner ℝ (e k) v) • f k) ∧
      (∀ w, T_pinv w ∈ (LinearMap.ker T)ᗮ) ∧
      (∀ w, T (T_pinv w) = ((LinearMap.range T).orthogonalProjectionOnto w :
        EuclideanSpace ℝ (Fin 2))) ∧
      (∀ v, T_adj_pinv v ∈ (LinearMap.ker T.adjoint)ᗮ) ∧
      (∀ v, T.adjoint (T_adj_pinv v) = ((LinearMap.range T.adjoint).orthogonalProjectionOnto v :
        EuclideanSpace ℝ (Fin 2))) ∧
      T ≠ 0 := by
  let u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let s : Fin 1 → ℝ := fun _ => 2
  let e : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ => u
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => (2 * inner ℝ u v) • u
      map_add' := fun x y => by
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c x => by
        simp [inner_smul_right, smul_smul]
        ring_nf }
  let T_pinv : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun w => ((2 : ℝ)⁻¹ * inner ℝ u w) • u
      map_add' := fun x y => by
        rw [inner_add_right, mul_add, add_smul]
      map_smul' := fun c x => by
        simp [inner_smul_right, smul_smul]
        ring_nf }
  have hu_norm : ‖u‖ = 1 := by
    simp [u]
  have he : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i; fin_cases j
    simp [e, hu_norm]
  have h_pos : ∀ k : Fin 1, 0 < s k := fun _ => by norm_num [s]
  have h_anti : Antitone s := fun _ _ _ => le_rfl
  have h_svd : ∀ v, T v = ∑ k : Fin 1, ((s k : ℝ) * inner ℝ (e k) v) • e k := by
    intro v
    simp [T, s, e]
  have h_sub := fundamental_subspace_bases_and_svd_identities T s e e h_pos h_anti he he h_svd
  have h_T_self_adj : T.adjoint = T := by
    ext w
    rw [h_sub.2.2.1 w]
    simp [T, s, e]
  have h_pinv_orth : ∀ w, T_pinv w ∈ (LinearMap.ker T)ᗮ := by
    intro w
    rw [h_sub.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  have h_pinv_proj : ∀ w, T (T_pinv w) = ((LinearMap.range T).orthogonalProjectionOnto w :
      EuclideanSpace ℝ (Fin 2)) := by
    intro w
    rw [orthogonalProjection_eq_span_orthonormal (LinearMap.range T) e h_sub.1 he w]
    simp [T, T_pinv, e, hu_norm, smul_smul]
    congr 1
    ring
  have h_T_ne : T ≠ 0 := by
    intro h0
    have h_val : T u = 0 := by simp [h0]
    have h_norm_val : ‖T u‖ = 2 := by
      simp [T, hu_norm, norm_smul]
    rw [h_val, norm_zero] at h_norm_val
    norm_num at h_norm_val
  refine ⟨T, T_pinv, T_pinv, s, e, e, h_pos, h_anti, he, he, h_svd,
    h_pinv_orth, h_pinv_proj, ?_, ?_, h_T_ne⟩
  · simpa [h_T_self_adj] using h_pinv_orth
  · simpa [h_T_self_adj] using h_pinv_proj

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.svd_of_adjoint_and_pseudoinverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms svd_of_adjoint_and_pseudoinverse

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.svd_of_adjoint_and_pseudoinverse_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms svd_of_adjoint_and_pseudoinverse_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5
