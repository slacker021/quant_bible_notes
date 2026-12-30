-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Volume: Linear Analysis 1, Module 7
# Chapter: Chapter 6 - Consequences of Singular Value Decomposition
# Target: Theorem: Courant-Fischer Min-Max Characterization of Singular Values
# Markdown Proof: [[Proof of Courant-Fischer Min-Max Characterization of Singular Values]]
# Primary Source: Horn and Johnson, *Matrix Analysis*, 2nd ed., 2012, Thm. 7.3.8
  (ISBN: 978-0-521-54823-6)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The orthonormal eigenbasis `e` of the Gram operator `adjoint T ∘ₗ T` with eigenvalues
  `(s j)^2` is taken as an explicit hypothesis corresponding to Step 1 of the proof
  (which invokes the Spectral Theorem on the positive self-adjoint Gram operator).
  Indices use 0-based `Fin n`, so `s_{n-k+1}` corresponds to `s ⟨n - k, _⟩`.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`, `[NormedAddCommGroup W]`,
  `[InnerProductSpace 𝕜 W]`, `[FiniteDimensional 𝕜 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open scoped BigOperators

section Helpers

/--
Establishes the spectral expansion of the squared norm `‖T v‖ ^ 2` in terms of an
orthonormal eigenbasis of the Gram operator `T* ∘ₗ T`.
-/
private lemma norm_apply_sq_eq_sum_singular_values
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {n : ℕ}
    (T : V →ₗ[𝕜] W)
    (s : Fin n → ℝ)
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (he : ∀ j, (LinearMap.adjoint T ∘ₗ T) (e j) = ((s j : 𝕜) ^ 2) • e j)
    (v : V) :
    ‖T v‖ ^ 2 = ∑ j : Fin n, (s j) ^ 2 * ‖inner 𝕜 (e j) v‖ ^ 2 := by
  have h_adj : inner 𝕜 (T v) (T v) = inner 𝕜 ((LinearMap.adjoint T ∘ₗ T) v) v := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
  have h_expand : v = ∑ j : Fin n, inner 𝕜 (e j) v • e j := by
    simpa [OrthonormalBasis.repr_apply_apply] using (e.sum_repr' v).symm
  have h_gram :
      (LinearMap.adjoint T ∘ₗ T) v =
        ∑ j : Fin n, (inner 𝕜 (e j) v * (s j : 𝕜) ^ 2) • e j := by
    conv_lhs => rw [h_expand]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, he j, smul_smul]
  have h_inner :
      inner 𝕜 (T v) (T v) =
        ∑ j : Fin n, ((s j : 𝕜) ^ 2) * (starRingEnd 𝕜 (inner 𝕜 (e j) v) * inner 𝕜 (e j) v) := by
    rw [h_adj, h_gram, sum_inner]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [inner_smul_left]
    simp only [map_mul, map_pow, RCLike.conj_ofReal]
    ring
  have h_re := congrArg RCLike.re h_inner
  rw [inner_self_eq_norm_sq, map_sum] at h_re
  calc
    ‖T v‖ ^ 2 = ∑ j : Fin n, RCLike.re
        (((s j : 𝕜) ^ 2) * (starRingEnd 𝕜 (inner 𝕜 (e j) v) * inner 𝕜 (e j) v)) := h_re
    _ = ∑ j : Fin n, (s j) ^ 2 * ‖inner 𝕜 (e j) v‖ ^ 2 := by
        refine Finset.sum_congr rfl ?_
        intro j _
        have h_norm_k :
            starRingEnd 𝕜 (inner 𝕜 (e j) v) * inner 𝕜 (e j) v =
              ((‖inner 𝕜 (e j) v‖ ^ 2 : ℝ) : 𝕜) := by
          rw [mul_comm, RCLike.mul_conj]
          push_cast
          rfl
        have h_s_k : ((s j : 𝕜) ^ 2) = (((s j) ^ 2 : ℝ) : 𝕜) := by
          norm_cast
        rw [h_norm_k, h_s_k]
        norm_cast

/--
Shows that a vector in the span of a subset of an orthonormal basis is orthogonal
to every basis vector outside that subset.
-/
private lemma inner_eq_zero_of_mem_span_subset
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (A : Finset (Fin n))
    {v : V}
    (hv : v ∈ Submodule.span 𝕜 (e '' (A : Set (Fin n))))
    {j : Fin n}
    (hj : j ∉ A) :
    inner 𝕜 (e j) v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · intro x hx
    rcases hx with ⟨i, hi, rfl⟩
    have hne : j ≠ i := fun h => hj (h ▸ hi)
    exact e.orthonormal.2 hne
  · exact inner_zero_right _
  · intro x y _ _ hx hy
    rw [inner_add_right, hx, hy, add_zero]
  · intro c x _ hx
    rw [inner_smul_right, hx, mul_zero]

/--
Computes the finite rank of the span of an indexed subset of an orthonormal basis.
-/
private lemma finrank_span_orthonormal_subset
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {n : ℕ}
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (A : Finset (Fin n)) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (e '' (A : Set (Fin n)))) = A.card := by
  have h_li : LinearIndependent 𝕜 (fun i : A => e i.val) :=
    e.orthonormal.linearIndependent.comp (fun i : A => i.val) Subtype.val_injective
  have h_range : Set.range (fun i : A => e i.val) = e '' (A : Set (Fin n)) := by
    ext x
    simp
  rw [← h_range, finrank_span_eq_card h_li, Fintype.card_coe]

end Helpers

-- Zone 5: Primary Target Theorem
/--
Courant-Fischer Min-Max Characterization of Singular Values:
For a linear map `T : V →ₗ[𝕜] W` between finite-dimensional inner product spaces with
`dim V = n ≥ 1`, singular values `s 0 ≥ s 1 ≥ ... ≥ s (n - 1) ≥ 0` realized by an
orthonormal eigenbasis `e` of `T* ∘ₗ T`, and `1 ≤ k ≤ n`, the minimum of the restricted
operator norm `‖T|_U‖_op` over all `k`-dimensional subspaces `U ≤ V` equals `s ⟨n - k, _⟩`
(corresponding to `s_{n-k+1}` in 1-based indexing).
-/
theorem courant_fischer_min_max_singular_values
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {n : ℕ}
    (hn : 1 ≤ n)
    (hdim : Module.finrank 𝕜 V = n)
    (T : V →ₗ[𝕜] W)
    (s : Fin n → ℝ)
    (hs_nonneg : ∀ j, 0 ≤ s j)
    (hs_anti : Antitone s)
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (he : ∀ j, (LinearMap.adjoint T ∘ₗ T) (e j) = ((s j : 𝕜) ^ 2) • e j)
    (k : ℕ)
    (hk1 : 1 ≤ k)
    (hk2 : k ≤ n) :
    IsLeast
      {r : ℝ | ∃ U : Submodule 𝕜 V, Module.finrank 𝕜 U = k ∧
        r = ‖(T.domRestrict U).toContinuousLinearMap‖}
      (s ⟨n - k, by omega⟩) := by
  let idx : Fin n := ⟨n - k, by omega⟩
  have _ : 1 ≤ n := hn
  have h_sidx_nonneg : 0 ≤ s idx := hs_nonneg idx
  -- Step 1: Construct the explicit k-dimensional subspace U₀ = span {e_j | n - k ≤ j}.
  let A : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => n - k ≤ j.val)
  have hA_card : A.card = k := by
    have h_bij : A.card = (Finset.Ico (n - k) n).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact Finset.mem_Ico.mpr ⟨hj, j.isLt⟩
      · intro j₁ _ j₂ _ h
        exact Fin.ext h
      · intro m hm
        rw [Finset.mem_Ico] at hm
        refine ⟨⟨m, hm.2⟩, ?_, rfl⟩
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hm.1
    rw [h_bij, Nat.card_Ico]
    omega
  let U₀ : Submodule 𝕜 V := Submodule.span 𝕜 (e '' (A : Set (Fin n)))
  have hU₀_dim : Module.finrank 𝕜 U₀ = k := by
    rw [finrank_span_orthonormal_subset e A, hA_card]
  -- Step 2: Upper bound ‖T|_{U₀}‖_op ≤ s idx.
  have h_upper : ‖(T.domRestrict U₀).toContinuousLinearMap‖ ≤ s idx := by
    refine ContinuousLinearMap.opNorm_le_bound _ h_sidx_nonneg ?_
    intro x
    have h_sq : ‖T x.val‖ ^ 2 ≤ (s idx * ‖x.val‖) ^ 2 := by
      have h_spec := norm_apply_sq_eq_sum_singular_values T s e he x.val
      have h_zero : ∀ j : Fin n, j ∉ A → ‖inner 𝕜 (e j) x.val‖ ^ 2 = 0 := by
        intro j hj
        rw [inner_eq_zero_of_mem_span_subset e A x.property hj, norm_zero, zero_pow two_ne_zero]
      have h_sum_T :
          ‖T x.val‖ ^ 2 = ∑ j ∈ A, (s j) ^ 2 * ‖inner 𝕜 (e j) x.val‖ ^ 2 := by
        rw [h_spec]
        symm
        refine Finset.sum_subset (Finset.subset_univ A) ?_
        intro j _ hj
        rw [h_zero j hj, mul_zero]
      have h_sum_v :
          ∑ j ∈ A, ‖inner 𝕜 (e j) x.val‖ ^ 2 = ‖x.val‖ ^ 2 := by
        have h_parseval : ∑ j : Fin n, ‖inner 𝕜 (e j) x.val‖ ^ 2 = ‖x.val‖ ^ 2 := by
          simpa [OrthonormalBasis.repr_apply_apply] using e.sum_sq_norm_inner_right x.val
        rw [← h_parseval]
        refine Finset.sum_subset (Finset.subset_univ A) ?_
        intro j _ hj
        exact h_zero j hj
      calc
        ‖T x.val‖ ^ 2
            = ∑ j ∈ A, (s j) ^ 2 * ‖inner 𝕜 (e j) x.val‖ ^ 2 := h_sum_T
        _ ≤ ∑ j ∈ A, (s idx) ^ 2 * ‖inner 𝕜 (e j) x.val‖ ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro j hj
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hle : idx ≤ j := hj
            have hs_le : s j ≤ s idx := hs_anti hle
            have hs_sq_le : (s j) ^ 2 ≤ (s idx) ^ 2 :=
              pow_le_pow_left₀ (hs_nonneg j) hs_le 2
            exact mul_le_mul_of_nonneg_right hs_sq_le (sq_nonneg _)
        _ = (s idx) ^ 2 * ∑ j ∈ A, ‖inner 𝕜 (e j) x.val‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (s idx) ^ 2 * ‖x.val‖ ^ 2 := by rw [h_sum_v]
        _ = (s idx * ‖x.val‖) ^ 2 := by ring
    change ‖T x.val‖ ≤ s idx * ‖x.val‖
    nlinarith [norm_nonneg (T x.val), mul_nonneg h_sidx_nonneg (norm_nonneg x.val)]
  -- Step 3: Lower bound s idx ≤ ‖T|_U‖_op for every k-dimensional subspace U ≤ V.
  have h_lower :
      ∀ r ∈ {r : ℝ | ∃ U : Submodule 𝕜 V, Module.finrank 𝕜 U = k ∧
        r = ‖(T.domRestrict U).toContinuousLinearMap‖},
      s idx ≤ r := by
    rintro r ⟨U, hU_dim, rfl⟩
    let B : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val ≤ n - k)
    have hB_card : B.card = n - k + 1 := by
      have h_bij : B.card = (Finset.Ico 0 (n - k + 1)).card := by
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
        · intro j₁ _ j₂ _ h
          exact Fin.ext h
        · intro m hm
          rw [Finset.mem_Ico] at hm
          refine ⟨⟨m, by omega⟩, ?_, rfl⟩
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
          omega
      rw [h_bij, Nat.card_Ico]
      omega
    let W₀ : Submodule 𝕜 V := Submodule.span 𝕜 (e '' (B : Set (Fin n)))
    have hW₀_dim : Module.finrank 𝕜 W₀ = n - k + 1 := by
      rw [finrank_span_orthonormal_subset e B, hB_card]
    have h_sup_le : Module.finrank 𝕜 (↥(U ⊔ W₀)) ≤ n := by
      calc
        Module.finrank 𝕜 (↥(U ⊔ W₀)) ≤ Module.finrank 𝕜 V := Submodule.finrank_le (U ⊔ W₀)
        _ = n := hdim
    have h_inf_pos : 0 < Module.finrank 𝕜 (↥(U ⊓ W₀)) := by
      have h_grass := Submodule.finrank_sup_add_finrank_inf_eq U W₀
      omega
    have h_exists_nonzero : ∃ u : V, u ∈ U ⊓ W₀ ∧ u ≠ 0 := by
      have h_ne_bot : (U ⊓ W₀) ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at h_inf_pos
        exact lt_irrefl 0 h_inf_pos
      exact Submodule.exists_mem_ne_zero_of_ne_bot h_ne_bot
    rcases h_exists_nonzero with ⟨u, ⟨huU, huW₀⟩, hu_ne⟩
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    have h_sq_ge : (s idx * ‖u‖) ^ 2 ≤ ‖T u‖ ^ 2 := by
      have h_spec := norm_apply_sq_eq_sum_singular_values T s e he u
      have h_zero : ∀ j : Fin n, j ∉ B → ‖inner 𝕜 (e j) u‖ ^ 2 = 0 := by
        intro j hj
        rw [inner_eq_zero_of_mem_span_subset e B huW₀ hj, norm_zero, zero_pow two_ne_zero]
      have h_sum_T :
          ‖T u‖ ^ 2 = ∑ j ∈ B, (s j) ^ 2 * ‖inner 𝕜 (e j) u‖ ^ 2 := by
        rw [h_spec]
        symm
        refine Finset.sum_subset (Finset.subset_univ B) ?_
        intro j _ hj
        rw [h_zero j hj, mul_zero]
      have h_sum_v :
          ∑ j ∈ B, ‖inner 𝕜 (e j) u‖ ^ 2 = ‖u‖ ^ 2 := by
        have h_parseval : ∑ j : Fin n, ‖inner 𝕜 (e j) u‖ ^ 2 = ‖u‖ ^ 2 := by
          simpa [OrthonormalBasis.repr_apply_apply] using e.sum_sq_norm_inner_right u
        rw [← h_parseval]
        refine Finset.sum_subset (Finset.subset_univ B) ?_
        intro j _ hj
        exact h_zero j hj
      calc
        (s idx * ‖u‖) ^ 2
            = (s idx) ^ 2 * ‖u‖ ^ 2 := by ring
        _ = (s idx) ^ 2 * ∑ j ∈ B, ‖inner 𝕜 (e j) u‖ ^ 2 := by rw [h_sum_v]
        _ = ∑ j ∈ B, (s idx) ^ 2 * ‖inner 𝕜 (e j) u‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ j ∈ B, (s j) ^ 2 * ‖inner 𝕜 (e j) u‖ ^ 2 := by
            refine Finset.sum_le_sum ?_
            intro j hj
            simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hle : j ≤ idx := hj
            have hs_ge : s idx ≤ s j := hs_anti hle
            have hs_sq_ge : (s idx) ^ 2 ≤ (s j) ^ 2 :=
              pow_le_pow_left₀ h_sidx_nonneg hs_ge 2
            exact mul_le_mul_of_nonneg_right hs_sq_ge (sq_nonneg _)
        _ = ‖T u‖ ^ 2 := h_sum_T.symm
    have h_Tu_ge : s idx * ‖u‖ ≤ ‖T u‖ := by
      nlinarith [norm_nonneg (T u), mul_nonneg h_sidx_nonneg (norm_nonneg u)]
    have h_Tu_le : ‖T u‖ ≤ ‖(T.domRestrict U).toContinuousLinearMap‖ * ‖u‖ := by
      simpa using ContinuousLinearMap.le_opNorm (T.domRestrict U).toContinuousLinearMap ⟨u, huU⟩
    nlinarith
  -- Step 4: Combine upper and lower bounds to establish IsLeast.
  have h_U₀_mem :
      ‖(T.domRestrict U₀).toContinuousLinearMap‖ ∈
        {r : ℝ | ∃ U : Submodule 𝕜 V, Module.finrank 𝕜 U = k ∧
          r = ‖(T.domRestrict U).toContinuousLinearMap‖} :=
    ⟨U₀, hU₀_dim, rfl⟩
  have h_eq : ‖(T.domRestrict U₀).toContinuousLinearMap‖ = s idx :=
    le_antisymm h_upper (h_lower _ h_U₀_mem)
  exact ⟨⟨U₀, hU₀_dim, h_eq.symm⟩, h_lower⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `courant_fischer_min_max_singular_values` are jointly
satisfiable by the non-trivial diagonal operator `T(x₀, x₁) = (3 x₀, 0)` on `ℝ²`
with `k = 1`, `s = (3, 0)`, and distinct singular values `s 0 ≠ s 1`.
-/
lemma courant_fischer_min_max_singular_values_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (s : Fin 2 → ℝ)
      (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))),
      1 ≤ 2 ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 ∧
      (∀ j, 0 ≤ s j) ∧
      Antitone s ∧
      (∀ j, (LinearMap.adjoint T ∘ₗ T) (e j) = ((s j : ℝ) ^ 2) • e j) ∧
      (1 : ℕ) ≤ 1 ∧
      (1 : ℕ) ≤ 2 ∧
      s 0 ≠ s 1 := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let s : Fin 2 → ℝ := ![3, 0]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then 3 * x i else 0)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  have h_self_adj : ∀ x y : EuclideanSpace ℝ (Fin 2),
      inner ℝ (T x) y = inner ℝ x (T y) := by
    intro x y
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T,
      LinearMap.coe_mk, AddHom.coe_mk, star_trivial, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_mul, mul_zero, add_zero]
    ring
  have h_adj_eq : LinearMap.adjoint T = T := by
    refine LinearMap.ext fun x => ?_
    refine ext_inner_right ℝ ?_
    intro y
    rw [LinearMap.adjoint_inner_left, h_self_adj]
  refine ⟨T, s, e, by norm_num, ?_, ?_, ?_, ?_, by norm_num, by norm_num, by simp [s]⟩
  · simp [finrank_euclideanSpace]
  · intro j
    fin_cases j <;> simp [s]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [s]
  · intro j
    rw [LinearMap.comp_apply, h_adj_eq]
    fin_cases j <;> ext i <;> fin_cases i <;> simp [T, e, s, EuclideanSpace.basisFun_apply]
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.courant_fischer_min_max_singular_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms courant_fischer_min_max_singular_values

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.courant_fischer_min_max_singular_values_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms courant_fischer_min_max_singular_values_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
