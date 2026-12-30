-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 6 - Consequences of Singular Value Decomposition
# Target: Theorem: Eckart-Young-Mirsky Best Low-Rank Approximation
# Markdown Proof: [[Proof of Eckart-Young-Mirsky Best Low-Rank Approximation]]
# Primary Source: C. Eckart and G. Young, *The approximation of one matrix by another of lower
  rank*, Psychometrika 1 (1936), 211-218; L. Mirsky, *Symmetric gauge functions and unitarily
  invariant norms*, Quart. J. Math. Oxford (2) 11 (1960), 50-59.
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` (unifying `ℝ` and `ℂ`),
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`,
  `[NormedAddCommGroup W]`, `[InnerProductSpace 𝕜 W]`, `[FiniteDimensional 𝕜 W]`.
  In Mathlib, `inner 𝕜 (e j) v` is linear in `v` and corresponds to `⟨v, e_j⟩_V` in the
  physics/Axler convention used by the Markdown proof.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open scoped BigOperators

section TruncatedSVD

variable {𝕜 V W : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Defines the rank-`k` truncated singular value decomposition operator associated with
singular values `s`, left singular vectors `f`, and right singular vectors `e`.

**Reference:** C. Eckart and G. Young, *The approximation of one matrix by another of lower rank*,
Psychometrika 1 (1936), 211-218.
-/
noncomputable def truncatedSVD
    {m : ℕ} (s : Fin m → ℝ) (e : Fin m → V) (f : Fin m → W) (k : ℕ) : V →ₗ[𝕜] W :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k),
    (s j : 𝕜) • (innerSL 𝕜 (e j)).toLinearMap.smulRight (f j)

/--
Verifies that `truncatedSVD` evaluates pointwise to the truncated singular value sum.
-/
lemma truncatedSVD_apply
    {m : ℕ} (s : Fin m → ℝ) (e : Fin m → V) (f : Fin m → W) (k : ℕ) (v : V) :
    truncatedSVD (𝕜 := 𝕜) s e f k v =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k),
        (s j : 𝕜) • inner 𝕜 (e j) v • f j := by
  simp [truncatedSVD, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply]

end TruncatedSVD

-- Zone 4: Private Algebraic Helper Lemmas
section Helpers

variable {𝕜 V : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/--
Establishes the squared-norm Parseval expansion for a finite linear combination of
orthonormal vectors indexed by a `Finset`.
-/
private lemma norm_sq_sum_orthonormal
    {ι : Type*} {u : ι → V} (h_u : Orthonormal 𝕜 u)
    (S : Finset ι) (c : ι → 𝕜) :
    ‖∑ i ∈ S, c i • u i‖ ^ 2 = ∑ i ∈ S, ‖c i‖ ^ 2 := by
  classical
  have h_sum : ∀ i ∈ S, inner 𝕜 (u i) (∑ j ∈ S, c j • u j) = c i := by
    intro i hi
    rw [inner_sum]
    rw [Finset.sum_eq_single i]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h_u.1 i]
      simp
    · intro j _ hji
      rw [inner_smul_right, h_u.2 hji.symm, mul_zero]
    · intro hni
      exact (hni hi).elim
  have h_inner : @inner 𝕜 V _ (∑ i ∈ S, c i • u i) (∑ j ∈ S, c j • u j) =
      ∑ i ∈ S, ((‖c i‖ ^ 2 : ℝ) : 𝕜) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_smul_left, h_sum i hi]
    rw [mul_comm, RCLike.mul_conj]
    norm_cast
  have h_re := congr_arg RCLike.re h_inner
  simp only [inner_self_eq_norm_sq, map_sum, RCLike.ofReal_re] at h_re
  exact h_re

/--
Establishes the cardinality of the index subset `{j : Fin m | j.val < k}` when `k ≤ m`.
-/
private lemma card_filter_lt_eq {m k : ℕ} (h_km : k ≤ m) :
    (Finset.univ.filter (fun j : Fin m => j.val < k)).card = k := by
  have h_bij :
      (Finset.univ.filter (fun j : Fin m => j.val < k)).card =
        (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij (fun (j : Fin m) hj => ⟨j.val, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_
    · intro _ _
      exact Finset.mem_univ _
    · intro a _ b _ hab
      exact Fin.ext (by simpa using congr_arg Fin.val hab)
    · intro b _
      refine ⟨⟨b.val, lt_of_lt_of_le b.isLt h_km⟩, ?_, Fin.ext rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩
  simpa using h_bij

end Helpers

-- Zone 5: Primary Target Theorem
/--
Establishes the Eckart-Young-Mirsky best low-rank approximation theorem in the operator norm.
For a finite-rank linear map `T : V →ₗ[𝕜] W` with positive non-increasing singular values
`s_0 ≥ s_1 ≥ ... ≥ s_{m-1} > 0` and `1 ≤ k < m`, the truncated SVD operator `T_k` has rank `k`,
achieves operator-norm error `‖T - T_k‖ = s_k`, and minimizes `‖T - S‖` over all linear maps `S`
with `finrank (range S) ≤ k`.
-/
theorem eckart_young_mirsky
    {𝕜 V W : Type*} [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (m k : ℕ)
    (h_k_pos : 1 ≤ k)
    (h_k_lt : k < m)
    (s : Fin m → ℝ)
    (h_s_pos : ∀ j : Fin m, 0 < s j)
    (h_s_anti : Antitone s)
    (e : Fin m → V)
    (h_e : Orthonormal 𝕜 e)
    (f : Fin m → W)
    (h_f : Orthonormal 𝕜 f)
    (T : V →ₗ[𝕜] W)
    (h_svd : ∀ v : V, T v = ∑ j : Fin m, (s j : 𝕜) • inner 𝕜 (e j) v • f j) :
    let Tk := truncatedSVD (𝕜 := 𝕜) s e f k
    Module.finrank 𝕜 (LinearMap.range Tk) = k ∧
    ‖(T - Tk).toContinuousLinearMap‖ = s ⟨k, h_k_lt⟩ ∧
    ∀ S : V →ₗ[𝕜] W,
      Module.finrank 𝕜 (LinearMap.range S) ≤ k →
      s ⟨k, h_k_lt⟩ ≤ ‖(T - S).toContinuousLinearMap‖ := by
  intro Tk
  classical
  have _ : 1 ≤ k := h_k_pos
  -- Part 1a: Rank of `Tk` equals `k`.
  let idxLt : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => j.val < k)
  let idxGe : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => ¬ j.val < k)
  have h_range_eq : LinearMap.range Tk = Submodule.span 𝕜 (f '' (idxLt : Set (Fin m))) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      rw [truncatedSVD_apply]
      refine Submodule.sum_mem _ fun j hj => ?_
      refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨j, hj, rfl⟩
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, hj, rfl⟩
      have h_val : Tk (e j) = (s j : 𝕜) • f j := by
        rw [truncatedSVD_apply]
        rw [Finset.sum_eq_single j]
        · rw [inner_self_eq_norm_sq_to_K, h_e.1 j]
          simp
        · intro i _ hij
          rw [h_e.2 hij, zero_smul, smul_zero]
        · intro hnj
          exact (hnj hj).elim
      have h_sj_ne : (s j : 𝕜) ≠ 0 := by
        exact_mod_cast ne_of_gt (h_s_pos j)
      refine ⟨(s j : 𝕜)⁻¹ • e j, ?_⟩
      rw [map_smul, h_val, smul_smul, inv_mul_cancel₀ h_sj_ne, one_smul]
  have h_rank : Module.finrank 𝕜 (LinearMap.range Tk) = k := by
    rw [h_range_eq]
    have h_li : LinearIndependent 𝕜 (fun j : idxLt => f j.val) :=
      h_f.linearIndependent.comp (fun j : idxLt => j.val) Subtype.val_injective
    have h_img : f '' (idxLt : Set (Fin m)) = Set.range (fun j : idxLt => f j.val) := by
      ext x
      simp [Set.mem_image, Set.mem_range]
    rw [h_img, finrank_span_eq_card h_li, Fintype.card_coe]
    exact card_filter_lt_eq (le_of_lt h_k_lt)
  -- Part 1b: Approximation error `‖T - Tk‖ = s k`.
  have h_diff_apply : ∀ v : V,
      (T - Tk) v = ∑ j ∈ idxGe, (s j : 𝕜) • inner 𝕜 (e j) v • f j := by
    intro v
    simp only [LinearMap.sub_apply, h_svd v]
    have h_split :
        ∑ j : Fin m, (s j : 𝕜) • inner 𝕜 (e j) v • f j =
          ∑ j ∈ idxLt, (s j : 𝕜) • inner 𝕜 (e j) v • f j +
          ∑ j ∈ idxGe, (s j : 𝕜) • inner 𝕜 (e j) v • f j := by
      simpa [idxLt, idxGe] using
        (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin m => j.val < k)
          (fun j => (s j : 𝕜) • inner 𝕜 (e j) v • f j)).symm
    rw [h_split]
    have h_Tk : Tk v = ∑ j ∈ idxLt, (s j : 𝕜) • inner 𝕜 (e j) v • f j := truncatedSVD_apply s e f k v
    rw [h_Tk]
    abel_nf
  have h_err_le : ‖(T - Tk).toContinuousLinearMap‖ ≤ s ⟨k, h_k_lt⟩ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_of_lt (h_s_pos ⟨k, h_k_lt⟩)) fun v => ?_
    change ‖(T - Tk) v‖ ≤ s ⟨k, h_k_lt⟩ * ‖v‖
    have h_sq : ‖(T - Tk) v‖ ^ 2 ≤ (s ⟨k, h_k_lt⟩ * ‖v‖) ^ 2 := by
      have h_eq : (T - Tk) v = ∑ j ∈ idxGe, ((s j : 𝕜) * inner 𝕜 (e j) v) • f j := by
        rw [h_diff_apply v]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul]
      rw [h_eq, norm_sq_sum_orthonormal h_f idxGe]
      have h_step1 :
          ∑ j ∈ idxGe, ‖(s j : 𝕜) * inner 𝕜 (e j) v‖ ^ 2 ≤
            ∑ j ∈ idxGe, (s ⟨k, h_k_lt⟩) ^ 2 * ‖inner 𝕜 (e j) v‖ ^ 2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have h_ge : (⟨k, h_k_lt⟩ : Fin m) ≤ j := by
          have : ¬ j.val < k := (Finset.mem_filter.mp hj).2
          exact Fin.le_def.mpr (Nat.le_of_not_lt this)
        have h_sle : s j ≤ s ⟨k, h_k_lt⟩ := h_s_anti h_ge
        have h_sj_nn : 0 ≤ s j := le_of_lt (h_s_pos j)
        rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (h_s_pos j), mul_pow]
        gcongr
      have h_step2 :
          ∑ j ∈ idxGe, (s ⟨k, h_k_lt⟩) ^ 2 * ‖inner 𝕜 (e j) v‖ ^ 2 =
            (s ⟨k, h_k_lt⟩) ^ 2 * ∑ j ∈ idxGe, ‖inner 𝕜 (e j) v‖ ^ 2 := by
        rw [← Finset.mul_sum]
      have h_bessel : ∑ j ∈ idxGe, ‖inner 𝕜 (e j) v‖ ^ 2 ≤ ‖v‖ ^ 2 :=
        h_e.sum_inner_products_le (s := idxGe) v
      calc
        ∑ j ∈ idxGe, ‖(s j : 𝕜) * inner 𝕜 (e j) v‖ ^ 2
            ≤ (s ⟨k, h_k_lt⟩) ^ 2 * ∑ j ∈ idxGe, ‖inner 𝕜 (e j) v‖ ^ 2 := by
              rw [← h_step2]; exact h_step1
        _ ≤ (s ⟨k, h_k_lt⟩) ^ 2 * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_left h_bessel (sq_nonneg _)
        _ = (s ⟨k, h_k_lt⟩ * ‖v‖) ^ 2 := by ring
    have h_prod_nn : 0 ≤ s ⟨k, h_k_lt⟩ * ‖v‖ := mul_nonneg (le_of_lt (h_s_pos ⟨k, h_k_lt⟩)) (norm_nonneg v)
    nlinarith [norm_nonneg ((T - Tk) v), h_prod_nn]
  have h_err_ge : s ⟨k, h_k_lt⟩ ≤ ‖(T - Tk).toContinuousLinearMap‖ := by
    have h_val : (T - Tk) (e ⟨k, h_k_lt⟩) = (s ⟨k, h_k_lt⟩ : 𝕜) • f ⟨k, h_k_lt⟩ := by
      rw [h_diff_apply (e ⟨k, h_k_lt⟩)]
      rw [Finset.sum_eq_single ⟨k, h_k_lt⟩]
      · rw [inner_self_eq_norm_sq_to_K, h_e.1 ⟨k, h_k_lt⟩]
        simp
      · intro i _ hik
        rw [h_e.2 hik, zero_smul, smul_zero]
      · intro hnk
        exact (hnk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_irrefl k⟩)).elim
    have h_norm_e : ‖e ⟨k, h_k_lt⟩‖ = 1 := h_e.1 ⟨k, h_k_lt⟩
    have h_norm_val : ‖(T - Tk) (e ⟨k, h_k_lt⟩)‖ = s ⟨k, h_k_lt⟩ := by
      rw [h_val, norm_smul, RCLike.norm_ofReal, abs_of_pos (h_s_pos ⟨k, h_k_lt⟩),
        h_f.1 ⟨k, h_k_lt⟩, mul_one]
    have h_bound := ContinuousLinearMap.le_opNorm (T - Tk).toContinuousLinearMap (e ⟨k, h_k_lt⟩)
    change ‖(T - Tk) (e ⟨k, h_k_lt⟩)‖ ≤ ‖(T - Tk).toContinuousLinearMap‖ * ‖e ⟨k, h_k_lt⟩‖ at h_bound
    rw [h_norm_val, h_norm_e, mul_one] at h_bound
    exact h_bound
  have h_err : ‖(T - Tk).toContinuousLinearMap‖ = s ⟨k, h_k_lt⟩ :=
    le_antisymm h_err_le h_err_ge
  -- Part 2: Lower bound for any linear map `S` with `finrank (range S) ≤ k`.
  have h_lower : ∀ S : V →ₗ[𝕜] W,
      Module.finrank 𝕜 (LinearMap.range S) ≤ k →
      s ⟨k, h_k_lt⟩ ≤ ‖(T - S).toContinuousLinearMap‖ := by
    intro S h_S_rank
    let g : Fin (k + 1) → LinearMap.range S :=
      fun i => ⟨S (e ⟨i.val, by omega⟩), LinearMap.mem_range_self S _⟩
    have h_not_li : ¬ LinearIndependent 𝕜 g := by
      intro h_li
      have h_card_le := h_li.fintype_card_le_finrank
      simp only [Fintype.card_fin] at h_card_le
      omega
    rw [Fintype.not_linearIndependent_iff] at h_not_li
    rcases h_not_li with ⟨a, h_a_sum, i₀, h_ai₀_ne⟩
    let v : V := ∑ i : Fin (k + 1), a i • e ⟨i.val, by omega⟩
    have h_Sv : S v = 0 := by
      have h_val := congr_arg Subtype.val h_a_sum
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, g] at h_val
      simpa [v, map_sum, map_smul] using h_val
    have h_e_sub : Orthonormal 𝕜 (fun i : Fin (k + 1) => e ⟨i.val, by omega⟩) :=
      h_e.comp (fun i : Fin (k + 1) => (⟨i.val, by omega⟩ : Fin m)) (by
        intro i j hij
        exact Fin.ext (by simpa using congr_arg Fin.val hij))
    have h_f_sub : Orthonormal 𝕜 (fun i : Fin (k + 1) => f ⟨i.val, by omega⟩) :=
      h_f.comp (fun i : Fin (k + 1) => (⟨i.val, by omega⟩ : Fin m)) (by
        intro i j hij
        exact Fin.ext (by simpa using congr_arg Fin.val hij))
    have h_v_norm_sq : ‖v‖ ^ 2 = ∑ i : Fin (k + 1), ‖a i‖ ^ 2 :=
      norm_sq_sum_orthonormal h_e_sub Finset.univ a
    have h_v_pos : 0 < ‖v‖ := by
      have h_sum_pos : 0 < ∑ i : Fin (k + 1), ‖a i‖ ^ 2 := by
        refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i₀, Finset.mem_univ i₀, ?_⟩
        exact pow_pos (norm_pos_iff.mpr h_ai₀_ne) 2
      have h_sq_pos : 0 < ‖v‖ ^ 2 := by linarith
      nlinarith [norm_nonneg v]
    have h_Te : ∀ i : Fin (k + 1),
        T (e ⟨i.val, by omega⟩) = (s ⟨i.val, by omega⟩ : 𝕜) • f ⟨i.val, by omega⟩ := by
      intro i
      rw [h_svd (e ⟨i.val, by omega⟩)]
      rw [Finset.sum_eq_single ⟨i.val, by omega⟩]
      · rw [inner_self_eq_norm_sq_to_K, h_e.1 ⟨i.val, by omega⟩]
        simp
      · intro j _ hji
        rw [h_e.2 hji, zero_smul, smul_zero]
      · intro hni
        exact (hni (Finset.mem_univ _)).elim
    have h_Tv : (T - S) v =
        ∑ i : Fin (k + 1), (a i * (s ⟨i.val, by omega⟩ : 𝕜)) • f ⟨i.val, by omega⟩ := by
      rw [LinearMap.sub_apply, h_Sv, sub_zero]
      simp only [v, map_sum, map_smul, h_Te, smul_smul]
    have h_Tv_sq : (s ⟨k, h_k_lt⟩ * ‖v‖) ^ 2 ≤ ‖(T - S) v‖ ^ 2 := by
      rw [h_Tv, norm_sq_sum_orthonormal h_f_sub Finset.univ]
      calc
        (s ⟨k, h_k_lt⟩ * ‖v‖) ^ 2 = (s ⟨k, h_k_lt⟩) ^ 2 * ‖v‖ ^ 2 := by ring
        _ = (s ⟨k, h_k_lt⟩) ^ 2 * ∑ i : Fin (k + 1), ‖a i‖ ^ 2 := by rw [h_v_norm_sq]
        _ = ∑ i : Fin (k + 1), (s ⟨k, h_k_lt⟩) ^ 2 * ‖a i‖ ^ 2 := by rw [Finset.mul_sum]
        _ ≤ ∑ i : Fin (k + 1), ‖a i * (s ⟨i.val, by omega⟩ : 𝕜)‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h_le : (⟨i.val, by omega⟩ : Fin m) ≤ ⟨k, h_k_lt⟩ := by
            exact Fin.le_def.mpr (Nat.le_of_lt_succ i.isLt)
          have h_sge : s ⟨k, h_k_lt⟩ ≤ s ⟨i.val, by omega⟩ := h_s_anti h_le
          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (h_s_pos ⟨i.val, by omega⟩), mul_pow,
            mul_comm (‖a i‖ ^ 2)]
          have h_sk_nn : 0 ≤ s ⟨k, h_k_lt⟩ := le_of_lt (h_s_pos ⟨k, h_k_lt⟩)
          gcongr
    have h_Tv_ge : s ⟨k, h_k_lt⟩ * ‖v‖ ≤ ‖(T - S) v‖ := by
      nlinarith [norm_nonneg ((T - S) v), h_v_pos, h_s_pos ⟨k, h_k_lt⟩]
    have h_op : ‖(T - S) v‖ ≤ ‖(T - S).toContinuousLinearMap‖ * ‖v‖ :=
      ContinuousLinearMap.le_opNorm (T - S).toContinuousLinearMap v
    nlinarith [h_v_pos]
  exact ⟨h_rank, h_err, h_lower⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `eckart_young_mirsky` are jointly satisfiable on `ℝ³`
with `m = 3`, `k = 1`, singular values `(5, 3, 1)`, and standard orthonormal basis vectors.
-/
lemma eckart_young_mirsky_witness :
    ∃ (s : Fin 3 → ℝ)
      (e : Fin 3 → EuclideanSpace ℝ (Fin 3))
      (T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)),
      1 ≤ (1 : ℕ) ∧ (1 : ℕ) < 3 ∧
      (∀ j : Fin 3, 0 < s j) ∧
      Antitone s ∧
      Orthonormal ℝ e ∧
      (∀ v, T v = ∑ j : Fin 3, s j • inner ℝ (e j) v • e j) ∧
      T ≠ 0 := by
  let s : Fin 3 → ℝ := ![5, 3, 1]
  let e : Fin 3 → EuclideanSpace ℝ (Fin 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    truncatedSVD (𝕜 := ℝ) s e e 3
  refine ⟨s, e, T, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j <;> simp [s]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢ ; norm_num
  · exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
  · intro v
    simp [T, truncatedSVD_apply]
  · intro h_zero
    have h_val := congr_arg (fun L => L (e 0)) h_zero
    have h_on : Orthonormal ℝ e := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal
    have h_Te0 : T (e 0) = (5 : ℝ) • e 0 := by
      simp only [T, truncatedSVD_apply]
      rw [Finset.sum_eq_single (0 : Fin 3)]
      · rw [inner_self_eq_norm_sq_to_K, h_on.1 0]
        simp [s]
      · intro j _ hj0
        rw [h_on.2 hj0, zero_smul, smul_zero]
      · intro h0
        simp at h0
    rw [h_Te0, LinearMap.zero_apply] at h_val
    have h_norm := congr_arg norm h_val
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), h_on.1 0, mul_one, norm_zero] at h_norm
    norm_num at h_norm

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.truncatedSVD_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms truncatedSVD_apply

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.eckart_young_mirsky' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eckart_young_mirsky

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.eckart_young_mirsky_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eckart_young_mirsky_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
