-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 6 - Inner Product Spaces, Chapter 2 - Orthonormal Bases
# Target: Proposition: Uniqueness, Positivity, and Linear-Dependence Detection of Gram-Schmidt
# Markdown Proof: [[Proof of Uniqueness, Positivity, and Linear-Dependence Detection of Gram-Schmidt]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 6.31–6.36
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.longLine false

namespace QuantBible.LinearAnalysis1.Module6.Chapter2

open scoped InnerProductSpace
open InnerProductSpace Submodule

section GramSchmidtResults

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

-- Zone 4: Private Algebraic Helper Lemmas
/--
A scalar of unit modulus that is a positive real number (cast into `𝕜`) must equal `1`.
-/
private lemma eq_one_of_norm_eq_one_of_eq_pos_real
    (c : 𝕜) (h_norm : ‖c‖ = 1) (r : ℝ) (hr : 0 < r) (h_eq : c = (r : 𝕜)) :
    c = 1 := by
  have hr_eq : r = 1 := by
    have h1 : ‖(r : 𝕜)‖ = 1 := by rwa [← h_eq]
    rw [RCLike.norm_ofReal, abs_of_pos hr] at h1
    exact h1
  rw [h_eq, hr_eq, RCLike.ofReal_one]

/--
If `c` satisfies `starRingEnd 𝕜 c * a = b` for strictly positive real numbers `a` and `b`
(cast into `𝕜`), and `‖c‖ = 1`, then `c = 1`.
-/
private lemma eq_one_of_conj_mul_pos_real
    (c : 𝕜) (h_norm : ‖c‖ = 1) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h_eq : (starRingEnd 𝕜 c) * (a : 𝕜) = (b : 𝕜)) :
    c = 1 := by
  have ha_ne : (a : 𝕜) ≠ 0 := by
    exact_mod_cast (ne_of_gt ha)
  have h_conj : starRingEnd 𝕜 c = ((b / a : ℝ) : 𝕜) := by
    apply mul_right_cancel₀ ha_ne
    rw [h_eq, ← RCLike.ofReal_mul, div_mul_cancel₀ b (ne_of_gt ha)]
  have h_c : c = ((b / a : ℝ) : 𝕜) := by
    have := congrArg (starRingEnd 𝕜) h_conj
    simpa [RCLike.conj_ofReal] using this
  exact eq_one_of_norm_eq_one_of_eq_pos_real c h_norm (b / a) (div_pos hb ha) h_c

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
**Part 1 (Positivity of `⟪v k, e k⟫`).**
For a linearly independent family `v : Fin m → V`, the Gram–Schmidt orthonormal vectors
`e k = gramSchmidtNormed 𝕜 v k` satisfy `⟪v k, e k⟫_𝕜 = (‖gramSchmidt 𝕜 v k‖ : 𝕜)`
with `0 < ‖gramSchmidt 𝕜 v k‖`.
-/
theorem gram_schmidt_positivity
    {m : ℕ} (v : Fin m → V) (hv : LinearIndependent 𝕜 v) (k : Fin m) :
    ⟪v k, gramSchmidtNormed 𝕜 v k⟫_𝕜 = (‖gramSchmidt 𝕜 v k‖ : 𝕜) ∧
      0 < ‖gramSchmidt 𝕜 v k‖ := by
  have h_ne : gramSchmidt 𝕜 v k ≠ 0 := gramSchmidt_ne_zero k hv
  have h_pos : 0 < ‖gramSchmidt 𝕜 v k‖ := norm_pos_iff.mpr h_ne
  refine ⟨?_, h_pos⟩
  have h_inner_self :
      ⟪v k, gramSchmidt 𝕜 v k⟫_𝕜 = (‖gramSchmidt 𝕜 v k‖ : 𝕜) ^ 2 := by
    have h_def :
        gramSchmidt 𝕜 v k =
          v k - ∑ j ∈ Finset.Iio k,
            orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k) := by
      rw [gramSchmidt_def]
      rfl
    have h_orth :
        ∀ j ∈ Finset.Iio k,
          ⟪(orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k) : V),
            gramSchmidt 𝕜 v k⟫_𝕜 = 0 := by
      intro j hj
      have hj_ne : j ≠ k := ne_of_lt (Finset.mem_Iio.mp hj)
      have h_mem :
          (orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k) : V) ∈
            𝕜 ∙ gramSchmidt 𝕜 v j :=
        (orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k)).property
      rw [Submodule.mem_span_singleton] at h_mem
      rcases h_mem with ⟨c, hc⟩
      rw [← hc, inner_smul_left]
      have h_gs_orth : ⟪gramSchmidt 𝕜 v j, gramSchmidt 𝕜 v k⟫_𝕜 = 0 :=
        gramSchmidt_orthogonal 𝕜 v hj_ne
      simp [h_gs_orth]
    have h_vk :
        v k = gramSchmidt 𝕜 v k +
          ∑ j ∈ Finset.Iio k,
            (orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k) : V) := by
      rw [h_def]
      abel
    rw [h_vk, inner_add_left, sum_inner]
    have h_sum_zero :
        ∑ j ∈ Finset.Iio k,
          ⟪(orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k) : V),
            gramSchmidt 𝕜 v k⟫_𝕜 = 0 :=
      Finset.sum_eq_zero h_orth
    rw [h_sum_zero, add_zero, inner_self_eq_norm_sq_to_K]
  rw [gramSchmidtNormed, inner_smul_right, h_inner_self]
  have h_norm_ne : (‖gramSchmidt 𝕜 v k‖ : 𝕜) ≠ 0 := by
    exact_mod_cast (ne_of_gt h_pos)
  rw [pow_two, ← mul_assoc, inv_mul_cancel₀ h_norm_ne, one_mul]

/--
**Part 2 (Uniqueness of the Gram–Schmidt Orthonormal List).**
If `v : Fin m → V` is linearly independent and `e' : Fin m → V` is an orthonormal family
having the same prefix spans as `v` and satisfying `⟪v k, e' k⟫_𝕜 = (r k : 𝕜)` with
`0 < r k` for all `k : Fin m`, then `e' = gramSchmidtNormed 𝕜 v`.
-/
theorem gram_schmidt_uniqueness
    {m : ℕ} (v : Fin m → V) (hv : LinearIndependent 𝕜 v)
    (e' : Fin m → V) (he'_orth : Orthonormal 𝕜 e')
    (he'_span : ∀ k : Fin m,
      span 𝕜 (e' '' Set.Iic k) = span 𝕜 (v '' Set.Iic k))
    (he'_pos : ∀ k : Fin m, ∃ r : ℝ, 0 < r ∧ ⟪v k, e' k⟫_𝕜 = (r : 𝕜)) :
    e' = gramSchmidtNormed 𝕜 v := by
  funext k
  have h_gs_orth : Orthonormal 𝕜 (gramSchmidtNormed 𝕜 v) :=
    gramSchmidtNormed_orthonormal hv
  suffices h_ind : ∀ n : ℕ, (hn : n < m) → e' ⟨n, hn⟩ = gramSchmidtNormed 𝕜 v ⟨n, hn⟩ by
    exact h_ind k.val k.isLt
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let k : Fin m := ⟨n, hn⟩
    have h_mem_span : e' k ∈ span 𝕜 (gramSchmidtNormed 𝕜 v '' Set.Iic k) := by
      have h1 : e' k ∈ span 𝕜 (e' '' Set.Iic k) :=
        subset_span ⟨k, Set.mem_Iic.mpr le_rfl, rfl⟩
      rw [he'_span k, ← span_gramSchmidt_Iic 𝕜 v k, ← span_gramSchmidtNormed v (Set.Iic k)] at h1
      exact h1
    have h_sub :
        e' k = ∑ j : Finset.Iic k,
          ⟪gramSchmidtNormed 𝕜 v j, e' k⟫_𝕜 • gramSchmidtNormed 𝕜 v j := by
      have h_mem_fin :
          e' k ∈ span 𝕜 (gramSchmidtNormed 𝕜 v '' (Finset.Iic k : Set (Fin m))) := by
        simpa [Finset.coe_Iic] using h_mem_span
      rw [Submodule.mem_span_image_finset_iff_exists_fun] at h_mem_fin
      rcases h_mem_fin with ⟨a, ha⟩
      have h_coeff : ∀ j : Finset.Iic k, a j = ⟪gramSchmidtNormed 𝕜 v j, e' k⟫_𝕜 := by
        intro j
        rw [← ha, inner_sum, Finset.sum_eq_single j]
        · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, h_gs_orth.1 j]
          simp
        · intro i _ hij
          have hij' : (j : Fin m) ≠ (i : Fin m) := fun h => hij (Subtype.ext h.symm)
          rw [inner_smul_right, h_gs_orth.2 hij', mul_zero]
        · intro hj'
          exact absurd (Finset.mem_univ j) hj'
      conv_lhs => rw [← ha]
      exact Finset.sum_congr rfl (fun j _ => by rw [h_coeff j])
    have h_coeff_zero :
        ∀ j ∈ Finset.Iic k, j ≠ k → ⟪gramSchmidtNormed 𝕜 v j, e' k⟫_𝕜 = 0 := by
      intro j hj hjk
      have hj_le : j.val ≤ n := Fin.le_def.mp (Finset.mem_Iic.mp hj)
      have hj_lt : j.val < n := lt_of_le_of_ne hj_le (fun h => hjk (Fin.ext h))
      rw [← ih j.val hj_lt j.isLt]
      exact he'_orth.2 hjk
    have h_eq_smul :
        e' k = ⟪gramSchmidtNormed 𝕜 v k, e' k⟫_𝕜 • gramSchmidtNormed 𝕜 v k := by
      let k' : Finset.Iic k := ⟨k, Finset.mem_Iic.mpr le_rfl⟩
      calc e' k
          = ∑ j : Finset.Iic k,
              ⟪gramSchmidtNormed 𝕜 v j, e' k⟫_𝕜 • gramSchmidtNormed 𝕜 v j := h_sub
        _ = ⟪gramSchmidtNormed 𝕜 v k', e' k⟫_𝕜 • gramSchmidtNormed 𝕜 v k' := by
            apply Finset.sum_eq_single k'
            · intro j _ hjk
              have hjk' : (j : Fin m) ≠ k := fun h => hjk (Subtype.ext h)
              rw [h_coeff_zero j j.property hjk', zero_smul]
            · intro hk'
              exact absurd (Finset.mem_univ k') hk'
    set c : 𝕜 := ⟪gramSchmidtNormed 𝕜 v k, e' k⟫_𝕜
    have h_c_norm : ‖c‖ = 1 := by
      have h1 : ‖e' k‖ = 1 := he'_orth.1 k
      have h2 : ‖gramSchmidtNormed 𝕜 v k‖ = 1 := h_gs_orth.1 k
      rw [h_eq_smul, norm_smul, h2, mul_one] at h1
      exact h1
    rcases he'_pos k with ⟨r, hr_pos, hr_eq⟩
    obtain ⟨h_gs_inner, h_gs_pos⟩ := gram_schmidt_positivity v hv k
    have h_rel : c * (‖gramSchmidt 𝕜 v k‖ : 𝕜) = (r : 𝕜) := by
      have h1 : ⟪v k, e' k⟫_𝕜 = c * ⟪v k, gramSchmidtNormed 𝕜 v k⟫_𝕜 := by
        rw [h_eq_smul, inner_smul_right]
      rw [hr_eq, h_gs_inner] at h1
      exact h1.symm
    have h_a_ne : (‖gramSchmidt 𝕜 v k‖ : 𝕜) ≠ 0 := by
      exact_mod_cast (ne_of_gt h_gs_pos)
    have h_c_eq : c = ((r / ‖gramSchmidt 𝕜 v k‖ : ℝ) : 𝕜) := by
      apply mul_right_cancel₀ h_a_ne
      rw [h_rel, ← RCLike.ofReal_mul, div_mul_cancel₀ r (ne_of_gt h_gs_pos)]
    have h_c_one : c = 1 :=
      eq_one_of_norm_eq_one_of_eq_pos_real c h_c_norm (r / ‖gramSchmidt 𝕜 v k‖)
        (div_pos hr_pos h_gs_pos) h_c_eq
    rw [h_eq_smul, h_c_one, one_smul]

/--
**Part 3 (Linear-Dependence Detection via `gramSchmidt 𝕜 v k = 0`).**
For an arbitrary family `v : Fin m → V`, `v` is linearly dependent if and only if
the Gram–Schmidt orthogonalization produces `gramSchmidt 𝕜 v k = 0` for some `k : Fin m`.
-/
theorem gram_schmidt_linear_dependent_iff
    {m : ℕ} (v : Fin m → V) :
    ¬ LinearIndependent 𝕜 v ↔ ∃ k : Fin m, gramSchmidt 𝕜 v k = 0 := by
  constructor
  · intro h_dep
    by_contra h_none
    push Not at h_none
    have h_span_eq : span 𝕜 (Set.range (gramSchmidt 𝕜 v)) = span 𝕜 (Set.range v) :=
      span_gramSchmidt 𝕜 v
    -- Since every `gramSchmidt 𝕜 v k ≠ 0`, `gramSchmidt 𝕜 v` is linearly independent.
    have h_gs_li : LinearIndependent 𝕜 (gramSchmidt 𝕜 v) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have h_inner : ⟪gramSchmidt 𝕜 v k, ∑ i, g i • gramSchmidt 𝕜 v i⟫_𝕜 = 0 := by
        rw [hg, inner_zero_right]
      rw [inner_sum] at h_inner
      have h_single :
          ∑ i, ⟪gramSchmidt 𝕜 v k, g i • gramSchmidt 𝕜 v i⟫_𝕜 =
            g k * ⟪gramSchmidt 𝕜 v k, gramSchmidt 𝕜 v k⟫_𝕜 := by
        rw [Finset.sum_eq_single k]
        · rw [inner_smul_right]
        · intro i _ hik
          rw [inner_smul_right, gramSchmidt_orthogonal 𝕜 v hik.symm, mul_zero]
        · intro hk
          exact absurd (Finset.mem_univ k) hk
      rw [h_single] at h_inner
      have h_self_ne : ⟪gramSchmidt 𝕜 v k, gramSchmidt 𝕜 v k⟫_𝕜 ≠ 0 := by
        rw [inner_self_ne_zero]
        exact h_none k
      exact (mul_eq_zero.mp h_inner).resolve_right h_self_ne
    -- By the finrank / cardinality argument on the span equality, `v` is linearly independent.
    have h_finrank :
        Module.finrank 𝕜 (span 𝕜 (Set.range v)) = m := by
      rw [← h_span_eq, finrank_span_eq_card h_gs_li, Fintype.card_fin]
    have h_v_li : LinearIndependent 𝕜 v := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      -- For every `i < k`, `v i` is orthogonal to `gramSchmidt 𝕜 v k`.
      have h_orth_lt : ∀ i k : Fin m, i < k → ⟪v i, gramSchmidt 𝕜 v k⟫_𝕜 = 0 := by
        intro i k hik
        have h_mem : v i ∈ span 𝕜 (gramSchmidt 𝕜 v '' Set.Iic i) := by
          rw [span_gramSchmidt_Iic 𝕜 v i]
          exact subset_span ⟨i, Set.mem_Iic.mpr le_rfl, rfl⟩
        refine Submodule.span_induction (p := fun y _ => ⟪y, gramSchmidt 𝕜 v k⟫_𝕜 = 0)
          ?mem ?zero ?add ?smul h_mem
        · rintro y ⟨j, hj, rfl⟩
          exact gramSchmidt_orthogonal 𝕜 v (ne_of_lt (lt_of_le_of_lt hj hik))
        · exact inner_zero_left _
        · intro y z _ _ hy hz; rw [inner_add_left, hy, hz, add_zero]
        · intro c y _ hy; rw [inner_smul_left, hy, mul_zero]
      -- For every `k`, `⟪v k, gramSchmidt 𝕜 v k⟫_𝕜 = ‖gramSchmidt 𝕜 v k‖^2 ≠ 0`.
      have h_self_ne : ∀ k : Fin m, ⟪v k, gramSchmidt 𝕜 v k⟫_𝕜 ≠ 0 := by
        intro k
        have h_def :
            gramSchmidt 𝕜 v k =
              v k - ∑ j ∈ Finset.Iio k,
                orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k) := by
          rw [gramSchmidt_def]
          rfl
        have h_vk :
            v k = gramSchmidt 𝕜 v k +
              ∑ j ∈ Finset.Iio k,
                (orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k) : V) := by
          rw [h_def]; abel
        have h_inner : ⟪v k, gramSchmidt 𝕜 v k⟫_𝕜 =
            ⟪gramSchmidt 𝕜 v k, gramSchmidt 𝕜 v k⟫_𝕜 := by
          rw [h_vk, inner_add_left, sum_inner]
          have h_zero : ∑ j ∈ Finset.Iio k,
              ⟪(orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k) : V),
                gramSchmidt 𝕜 v k⟫_𝕜 = 0 := by
            apply Finset.sum_eq_zero
            intro j hj
            have h_mem := (orthogonalProjectionOnto (𝕜 ∙ gramSchmidt 𝕜 v j) (v k)).property
            rw [Submodule.mem_span_singleton] at h_mem
            rcases h_mem with ⟨c, hc⟩
            rw [← hc, inner_smul_left,
              gramSchmidt_orthogonal 𝕜 v (ne_of_lt (Finset.mem_Iio.mp hj)), mul_zero]
          rw [h_zero, add_zero]
        rw [h_inner, inner_self_ne_zero]
        exact h_none k
      -- Downward induction on `k` (i.e. induction on `m - 1 - k.val`).
      have h_down : ∀ d : ℕ, ∀ k : Fin m, m - 1 - k.val = d → g k = 0 := by
        intro d
        induction d using Nat.strong_induction_on with
        | ind d ih =>
          intro k hk
          have h_inner : ⟪∑ i, g i • v i, gramSchmidt 𝕜 v k⟫_𝕜 = 0 := by
            rw [hg, inner_zero_left]
          rw [sum_inner] at h_inner
          have h_single :
              ∑ i, ⟪g i • v i, gramSchmidt 𝕜 v k⟫_𝕜 =
                starRingEnd 𝕜 (g k) * ⟪v k, gramSchmidt 𝕜 v k⟫_𝕜 := by
            rw [Finset.sum_eq_single k]
            · rw [inner_smul_left]
            · intro i _ hik
              rw [inner_smul_left]
              rcases lt_or_gt_of_ne hik with hlt | hgt
              · rw [h_orth_lt i k hlt, mul_zero]
              · have hd_lt : m - 1 - i.val < d := by omega
                rw [ih (m - 1 - i.val) hd_lt i rfl, map_zero, zero_mul]
            · intro hk'
              exact absurd (Finset.mem_univ k) hk'
          rw [h_single] at h_inner
          have h_conj : starRingEnd 𝕜 (g k) = 0 :=
            (mul_eq_zero.mp h_inner).resolve_right (h_self_ne k)
          exact (map_eq_zero_iff _ (starRingEnd 𝕜).injective).mp h_conj
      intro k
      exact h_down (m - 1 - k.val) k rfl
    exact h_dep h_v_li
  · rintro ⟨k, hk⟩ h_li
    exact gramSchmidt_ne_zero k h_li hk

end GramSchmidtResults

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of all three parts are jointly satisfiable in `EuclideanSpace ℝ (Fin 2)`:
a linearly independent pair `v₁ = (1, 0), v₂ = (1, 1)` yields `⟪v k, e k⟫ > 0`, while the linearly
dependent pair `w₁ = (1, 0), w₂ = (1, 0)` yields `gramSchmidt ℝ w 1 = 0`.
-/
lemma gram_schmidt_uniqueness_witness :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (w : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      LinearIndependent ℝ v ∧
      (∀ k : Fin 2, 0 < ‖gramSchmidt ℝ v k‖) ∧
      ¬ LinearIndependent ℝ w ∧
      gramSchmidt ℝ w 1 = 0 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e0 + e1]
  let w : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e0]
  have hv : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 + g 1 = 0 := by
      have := congrArg (fun x => x 0) hg
      simpa [v, e0, e1, Fin.sum_univ_two] using this
    have h1 : g 1 = 0 := by
      have := congrArg (fun x => x 1) hg
      simpa [v, e0, e1, Fin.sum_univ_two] using this
    intro i
    fin_cases i
    · change g 0 = 0
      linarith
    · exact h1
  have hw_dep : ¬ LinearIndependent ℝ w := by
    intro h_li
    have h_eq : w 0 = w 1 := rfl
    exact absurd (h_li.injective h_eq) (by decide)
  refine ⟨v, w, hv, fun k => (gram_schmidt_positivity v hv k).2, hw_dep, ?_⟩
  have h_gs_zero : ∃ k : Fin 2, gramSchmidt ℝ w k = 0 :=
    (gram_schmidt_linear_dependent_iff w).mp hw_dep
  rcases h_gs_zero with ⟨k, hk⟩
  fin_cases k
  · exfalso
    change gramSchmidt ℝ w 0 = 0 at hk
    have h0 : gramSchmidt ℝ w 0 = e0 := by
      rw [gramSchmidt_def]
      have h_empty : Finset.Iio (0 : Fin 2) = ∅ := by
        ext i
        simp
      simp [h_empty, w]
    rw [h0] at hk
    have : (1 : ℝ) = 0 := by
      have := congrArg (fun x => x 0) hk
      simp [e0] at this
    norm_num at this
  · exact hk

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter2.gram_schmidt_positivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_schmidt_positivity

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter2.gram_schmidt_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_schmidt_uniqueness

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter2.gram_schmidt_linear_dependent_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_schmidt_linear_dependent_iff

/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter2.gram_schmidt_uniqueness_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_schmidt_uniqueness_witness

end QuantBible.LinearAnalysis1.Module6.Chapter2
