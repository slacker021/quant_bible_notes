-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.CauchySchwarzInequality

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 1
# Target: Theorem: Triangle Inequality and Reverse Triangle Inequality
# Markdown Proof: [[Proof of the Triangle Inequality and Reverse Triangle Inequality]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorems 6.18 and 6.19
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` captures `𝔽 ∈ {ℝ, ℂ}`,
  and `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]` captures an arbitrary
  (not necessarily finite-dimensional) inner product space over `𝔽` with induced norm.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expands the squared norm of a sum `‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 Re⟪u, v⟫_𝕜`
in an arbitrary inner product space over `ℝ` or `ℂ`.
-/
private lemma norm_add_sq_eq_re_inner
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * RCLike.re (inner 𝕜 u v) := by
  have h_expand :
      inner 𝕜 (u + v) (u + v) =
        inner 𝕜 u u + inner 𝕜 v v + inner 𝕜 u v + inner 𝕜 v u := by
    calc
      inner 𝕜 (u + v) (u + v)
          = inner 𝕜 u (u + v) + inner 𝕜 v (u + v) := inner_add_left u v (u + v)
      _ = (inner 𝕜 u u + inner 𝕜 u v) + (inner 𝕜 v u + inner 𝕜 v v) := by
            rw [inner_add_right, inner_add_right]
      _ = inner 𝕜 u u + inner 𝕜 v v + inner 𝕜 u v + inner 𝕜 v u := by ring
  have h_re := congrArg RCLike.re h_expand
  have h_self_lhs : RCLike.re (inner 𝕜 (u + v) (u + v)) = ‖u + v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (u + v)]
    norm_cast
  have h_self_u : RCLike.re (inner 𝕜 u u) = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) u]
    norm_cast
  have h_self_v : RCLike.re (inner 𝕜 v v) = ‖v‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v]
    norm_cast
  have h_symm_re : RCLike.re (inner 𝕜 v u) = RCLike.re (inner 𝕜 u v) := by
    rw [← inner_conj_symm u v, RCLike.conj_re]
  rw [h_self_lhs] at h_re
  simp only [map_add, h_self_u, h_self_v, h_symm_re] at h_re
  linarith

/--
Shows that a scalar `z ∈ {ℝ, ℂ}` satisfies `Re(z) = ‖z‖` if and only if
`z` equals the nonnegative real scalar `‖z‖` embedded into `𝕜`.
-/
private lemma re_eq_norm_iff_eq_ofReal_norm
    {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    RCLike.re z = ‖z‖ ↔ z = ((‖z‖ : ℝ) : 𝕜) := by
  constructor
  · intro h_re
    apply RCLike.ext
    · simp [h_re]
    · have h_sq : RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z = ‖z‖ * ‖z‖ := by
        have h_mc := congrArg RCLike.re (RCLike.mul_conj z)
        have h_lhs : RCLike.re (z * starRingEnd 𝕜 z) =
            RCLike.re z * RCLike.re z + RCLike.im z * RCLike.im z := by
          simp [RCLike.mul_re]
        have h_rhs : RCLike.re (((‖z‖ : 𝕜) ^ 2)) = ‖z‖ * ‖z‖ := by
          norm_cast
          ring
        linarith
      have h_im_sq : RCLike.im z * RCLike.im z = 0 := by
        rw [h_re] at h_sq
        linarith
      have h_im : RCLike.im z = 0 := mul_self_eq_zero.mp h_im_sq
      simp [h_im]
  · intro h_eq
    rw [h_eq]
    simp

-- Zone 5: Primary Target Theorems
/--
Establishes the triangle inequality `‖u + v‖ ≤ ‖u‖ + ‖v‖` for all vectors `u, v`
in an arbitrary inner product space over `ℝ` or `ℂ`.
-/
theorem triangle_inequality
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    ‖u + v‖ ≤ ‖u‖ + ‖v‖ := by
  have h_expand := norm_add_sq_eq_re_inner (𝕜 := 𝕜) u v
  have h_re_le : RCLike.re (inner 𝕜 u v) ≤ ‖inner 𝕜 u v‖ := RCLike.re_le_norm _
  have h_cs : ‖inner 𝕜 u v‖ ≤ ‖u‖ * ‖v‖ := cauchy_schwarz_inequality u v
  have h_sq_le : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 := by
    calc
      ‖u + v‖ ^ 2
          = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * RCLike.re (inner 𝕜 u v) := h_expand
      _ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * ‖inner 𝕜 u v‖ := by linarith
      _ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (‖u‖ * ‖v‖) := by linarith
      _ = (‖u‖ + ‖v‖) ^ 2 := by ring
  have h_lhs_nonneg : 0 ≤ ‖u + v‖ := norm_nonneg _
  have h_rhs_nonneg : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg u) (norm_nonneg v)
  nlinarith

/--
Characterizes equality in the triangle inequality: `‖u + v‖ = ‖u‖ + ‖v‖` holds
if and only if one of `u, v` is a nonnegative real scalar multiple of the other.
-/
theorem triangle_inequality_eq_iff
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    ‖u + v‖ = ‖u‖ + ‖v‖ ↔
      (∃ c : ℝ, 0 ≤ c ∧ u = (c : 𝕜) • v) ∨ (∃ c : ℝ, 0 ≤ c ∧ v = (c : 𝕜) • u) := by
  constructor
  · intro h_eq
    have h_sq_eq : ‖u + v‖ ^ 2 = (‖u‖ + ‖v‖) ^ 2 := by rw [h_eq]
    have h_expand := norm_add_sq_eq_re_inner (𝕜 := 𝕜) u v
    have h_re_le : RCLike.re (inner 𝕜 u v) ≤ ‖inner 𝕜 u v‖ := RCLike.re_le_norm _
    have h_cs : ‖inner 𝕜 u v‖ ≤ ‖u‖ * ‖v‖ := cauchy_schwarz_inequality u v
    have h_re_eq_norm : RCLike.re (inner 𝕜 u v) = ‖inner 𝕜 u v‖ := by linarith
    have h_cs_eq : ‖inner 𝕜 u v‖ = ‖u‖ * ‖v‖ := by linarith
    have h_inner_eq : inner 𝕜 u v = ((‖u‖ * ‖v‖ : ℝ) : 𝕜) := by
      rw [← h_cs_eq]
      exact (re_eq_norm_iff_eq_ofReal_norm (inner 𝕜 u v)).mp h_re_eq_norm
    by_cases hu : u = 0
    · left
      exact ⟨0, le_rfl, by simp [hu]⟩
    · by_cases hv : v = 0
      · right
        exact ⟨0, le_rfl, by simp [hv]⟩
      · have h_dep : (∃ lam : 𝕜, u = lam • v) ∨ (∃ lam : 𝕜, v = lam • u) :=
          (cauchy_schwarz_eq_iff u v).mp h_cs_eq
        have h_u_smul_v : ∃ lam : 𝕜, u = lam • v := by
          rcases h_dep with h | ⟨lam, h_v_eq⟩
          · exact h
          · have h_lam_ne : lam ≠ 0 := by
              intro h0
              rw [h0, zero_smul] at h_v_eq
              exact hv h_v_eq
            refine ⟨lam⁻¹, ?_⟩
            rw [h_v_eq, inv_smul_smul₀ h_lam_ne]
        rcases h_u_smul_v with ⟨lam, rfl⟩
        have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        have hv_sq_ne : ((‖v‖ : 𝕜) ^ 2) ≠ 0 := by
          exact_mod_cast (pow_ne_zero 2 (ne_of_gt hv_norm_pos))
        have h_mul_eq : starRingEnd 𝕜 lam * ((‖v‖ : 𝕜) ^ 2) = (‖lam‖ : 𝕜) * ((‖v‖ : 𝕜) ^ 2) := by
          calc
            starRingEnd 𝕜 lam * ((‖v‖ : 𝕜) ^ 2)
                = starRingEnd 𝕜 lam * inner 𝕜 v v := by
                    rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v]
            _ = inner 𝕜 (lam • v) v := (inner_smul_left v v lam).symm
            _ = ((‖lam • v‖ * ‖v‖ : ℝ) : 𝕜) := h_inner_eq
            _ = ((‖lam‖ * ‖v‖ * ‖v‖ : ℝ) : 𝕜) := by rw [norm_smul]
            _ = (‖lam‖ : 𝕜) * ((‖v‖ : 𝕜) ^ 2) := by
                  push_cast
                  ring
        have h_conj_eq : starRingEnd 𝕜 lam = (‖lam‖ : 𝕜) :=
          mul_right_cancel₀ hv_sq_ne h_mul_eq
        have h_lam_eq : lam = (‖lam‖ : 𝕜) := by
          have := congrArg (starRingEnd 𝕜) h_conj_eq
          simpa using this
        left
        exact ⟨‖lam‖, norm_nonneg lam, by rw [← h_lam_eq]⟩
  · intro h_smul
    have h_lhs_nonneg : 0 ≤ ‖u + v‖ := norm_nonneg _
    have h_rhs_nonneg : 0 ≤ ‖u‖ + ‖v‖ := add_nonneg (norm_nonneg u) (norm_nonneg v)
    rcases h_smul with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · have h_inner : inner 𝕜 ((c : 𝕜) • v) v = ((‖(c : 𝕜) • v‖ * ‖v‖ : ℝ) : 𝕜) := by
        calc
          inner 𝕜 ((c : 𝕜) • v) v
              = starRingEnd 𝕜 (c : 𝕜) * inner 𝕜 v v := inner_smul_left v v (c : 𝕜)
          _ = (c : 𝕜) * ((‖v‖ : 𝕜) ^ 2) := by
                rw [RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v]
          _ = ((c * ‖v‖ * ‖v‖ : ℝ) : 𝕜) := by
                push_cast
                ring
          _ = ((‖(c : 𝕜) • v‖ * ‖v‖ : ℝ) : 𝕜) := by
                rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]
      have h_re : RCLike.re (inner 𝕜 ((c : 𝕜) • v) v) = ‖(c : 𝕜) • v‖ * ‖v‖ := by
        rw [h_inner]
        simp
      have h_sq_eq : ‖(c : 𝕜) • v + v‖ ^ 2 = (‖(c : 𝕜) • v‖ + ‖v‖) ^ 2 := by
        calc
          ‖(c : 𝕜) • v + v‖ ^ 2
              = ‖(c : 𝕜) • v‖ ^ 2 + ‖v‖ ^ 2 + 2 * RCLike.re (inner 𝕜 ((c : 𝕜) • v) v) :=
                  norm_add_sq_eq_re_inner ((c : 𝕜) • v) v
          _ = ‖(c : 𝕜) • v‖ ^ 2 + ‖v‖ ^ 2 + 2 * (‖(c : 𝕜) • v‖ * ‖v‖) := by rw [h_re]
          _ = (‖(c : 𝕜) • v‖ + ‖v‖) ^ 2 := by ring
      nlinarith
    · have h_inner : inner 𝕜 u ((c : 𝕜) • u) = ((‖u‖ * ‖(c : 𝕜) • u‖ : ℝ) : 𝕜) := by
        calc
          inner 𝕜 u ((c : 𝕜) • u)
              = (c : 𝕜) * inner 𝕜 u u := inner_smul_right u u (c : 𝕜)
          _ = (c : 𝕜) * ((‖u‖ : 𝕜) ^ 2) := by
                rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) u]
          _ = ((‖u‖ * (c * ‖u‖) : ℝ) : 𝕜) := by
                push_cast
                ring
          _ = ((‖u‖ * ‖(c : 𝕜) • u‖ : ℝ) : 𝕜) := by
                rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hc]
      have h_re : RCLike.re (inner 𝕜 u ((c : 𝕜) • u)) = ‖u‖ * ‖(c : 𝕜) • u‖ := by
        rw [h_inner]
        simp
      have h_sq_eq : ‖u + (c : 𝕜) • u‖ ^ 2 = (‖u‖ + ‖(c : 𝕜) • u‖) ^ 2 := by
        calc
          ‖u + (c : 𝕜) • u‖ ^ 2
              = ‖u‖ ^ 2 + ‖(c : 𝕜) • u‖ ^ 2 + 2 * RCLike.re (inner 𝕜 u ((c : 𝕜) • u)) :=
                  norm_add_sq_eq_re_inner u ((c : 𝕜) • u)
          _ = ‖u‖ ^ 2 + ‖(c : 𝕜) • u‖ ^ 2 + 2 * (‖u‖ * ‖(c : 𝕜) • u‖) := by rw [h_re]
          _ = (‖u‖ + ‖(c : 𝕜) • u‖) ^ 2 := by ring
      nlinarith

/--
Establishes the reverse triangle inequality `|‖u‖ - ‖v‖| ≤ ‖u - v‖` for all
vectors `u, v` in an arbitrary inner product space over `ℝ` or `ℂ`.
-/
theorem reverse_triangle_inequality
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    |‖u‖ - ‖v‖| ≤ ‖u - v‖ := by
  have h1 : ‖u‖ - ‖v‖ ≤ ‖u - v‖ := by
    have h := triangle_inequality (𝕜 := 𝕜) (u - v) v
    rw [sub_add_cancel] at h
    linarith
  have h2 : -(‖u‖ - ‖v‖) ≤ ‖u - v‖ := by
    have h := triangle_inequality (𝕜 := 𝕜) (v - u) u
    rw [sub_add_cancel, norm_sub_rev v u] at h
    linarith
  exact abs_le.mpr ⟨by linarith, h1⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy of the triangle and reverse triangle
inequalities in `EuclideanSpace 𝕜 (Fin 2)`: `u = (1, 0)` and `v = (0, 1)` satisfy
`‖u + v‖ = √2 < 2 = ‖u‖ + ‖v‖` and `|‖u‖ - ‖v‖| = 0 < √2 = ‖u - v‖`.
-/
lemma triangle_and_reverse_triangle_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (u v : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧ v ≠ 0 ∧
      ‖u + v‖ < ‖u‖ + ‖v‖ ∧
      |‖u‖ - ‖v‖| < ‖u - v‖ := by
  let u : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [u] at h0
  have hv : v ≠ 0 := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 1) h
    simp [v] at h1
  have h_u_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, Fin.sum_univ_two]
  have h_v_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_two]
  have h_u_norm : ‖u‖ = 1 := by nlinarith [norm_nonneg u]
  have h_v_norm : ‖v‖ = 1 := by nlinarith [norm_nonneg v]
  have h_add_sq : ‖u + v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, v, Fin.sum_univ_two]
    norm_num
  have h_sub_sq : ‖u - v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, v, Fin.sum_univ_two]
    norm_num
  have h_tri_strict : ‖u + v‖ < ‖u‖ + ‖v‖ := by
    rw [h_u_norm, h_v_norm]
    nlinarith [norm_nonneg (u + v)]
  have h_rev_strict : |‖u‖ - ‖v‖| < ‖u - v‖ := by
    rw [h_u_norm, h_v_norm, sub_self, abs_zero]
    nlinarith [norm_nonneg (u - v)]
  exact ⟨u, v, hu, hv, h_tri_strict, h_rev_strict⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.triangle_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triangle_inequality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.triangle_inequality_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triangle_inequality_eq_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.reverse_triangle_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reverse_triangle_inequality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.triangle_and_reverse_triangle_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms triangle_and_reverse_triangle_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1
