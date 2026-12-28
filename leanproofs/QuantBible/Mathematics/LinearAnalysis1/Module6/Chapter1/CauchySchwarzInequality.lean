-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.PythagoreanTheorem

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 1
# Target: Theorem: Cauchy-Schwarz Inequality
# Markdown Proof: [[Proof of the Cauchy-Schwarz Inequality]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 6.14
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` captures `𝔽 ∈ {ℝ, ℂ}`,
  and `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]` captures an arbitrary
  (not necessarily finite-dimensional) inner product space over `𝔽` with induced norm.
  Note that Mathlib's `InnerProductSpace` convention is conjugate-linear in the first
  argument and linear in the second argument; accordingly, in the `v ≠ 0` orthogonal
  decomposition we use `c = ⟪v, u⟫_𝕜 / ‖v‖²`, whose norm equals `‖⟪u, v⟫_𝕜‖ / ‖v‖²`
  by conjugate symmetry.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Computes the squared norm of a scalar multiple `‖c • v‖ ^ 2 = ‖c‖ ^ 2 * ‖v‖ ^ 2`
in an arbitrary inner product space.
-/
private lemma norm_smul_sq_eq
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (c : 𝕜) (v : V) :
    ‖c • v‖ ^ 2 = ‖c‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow]

/--
Establishes orthogonality of `c • v` and `w = u - c • v` where `c = ⟪v, u⟫_𝕜 / ‖v‖²`
for any nonzero vector `v`.
-/
private lemma orth_decomp_inner_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V)
    (hv : v ≠ 0) :
    let c : 𝕜 := inner 𝕜 v u / ((‖v‖ : 𝕜) ^ 2)
    inner 𝕜 (c • v) (u - c • v) = 0 := by
  intro c
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_sq_ne : ((‖v‖ : 𝕜) ^ 2) ≠ 0 := by
    exact_mod_cast (pow_ne_zero 2 (ne_of_gt hv_norm_pos))
  have h_v_w : inner 𝕜 v (u - c • v) = 0 := by
    calc
      inner 𝕜 v (u - c • v)
          = inner 𝕜 v u - inner 𝕜 v (c • v) := inner_sub_right v u (c • v)
      _ = inner 𝕜 v u - c * inner 𝕜 v v := by rw [inner_smul_right]
      _ = inner 𝕜 v u - (inner 𝕜 v u / ((‖v‖ : 𝕜) ^ 2)) * ((‖v‖ : 𝕜) ^ 2) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v]
      _ = inner 𝕜 v u - inner 𝕜 v u := by
            rw [div_mul_cancel₀ _ hv_sq_ne]
      _ = 0 := sub_self _
  calc
    inner 𝕜 (c • v) (u - c • v)
        = starRingEnd 𝕜 c * inner 𝕜 v (u - c • v) := inner_smul_left v (u - c • v) c
    _ = starRingEnd 𝕜 c * 0 := by rw [h_v_w]
    _ = 0 := mul_zero _

-- Zone 5: Primary Target Theorems
/--
Establishes the Cauchy-Schwarz inequality `‖⟪u, v⟫_𝕜‖ ≤ ‖u‖ * ‖v‖` for all
vectors `u, v` in an arbitrary inner product space over `ℝ` or `ℂ`, proved via
one-dimensional orthogonal decomposition and the Pythagorean theorem.
-/
theorem cauchy_schwarz_inequality
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    ‖inner 𝕜 u v‖ ≤ ‖u‖ * ‖v‖ := by
  by_cases hv : v = 0
  · -- Case 1: `v = 0` (includes the zero space `V = {0}`).
    subst hv
    simp [inner_zero_right]
  · -- Case 2: `v ≠ 0`.
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := by positivity
    let c : 𝕜 := inner 𝕜 v u / ((‖v‖ : 𝕜) ^ 2)
    let w : V := u - c • v
    have h_decomp : u = c • v + w := by
      simp [w]
    have h_orth : inner 𝕜 (c • v) w = 0 := orth_decomp_inner_zero u v hv
    have h_pyth : ‖u‖ ^ 2 = ‖c • v‖ ^ 2 + ‖w‖ ^ 2 := by
      calc
        ‖u‖ ^ 2 = ‖c • v + w‖ ^ 2 := by rw [← h_decomp]
        _ = ‖c • v‖ ^ 2 + ‖w‖ ^ 2 := pythagorean_theorem (c • v) w h_orth
    have h_inner_norm_symm : ‖inner 𝕜 v u‖ = ‖inner 𝕜 u v‖ := by
      rw [← inner_conj_symm u v, RCLike.norm_conj]
    have h_cv_sq : ‖c • v‖ ^ 2 = ‖inner 𝕜 u v‖ ^ 2 / ‖v‖ ^ 2 := by
      have h_c_norm : ‖c‖ = ‖inner 𝕜 u v‖ / ‖v‖ ^ 2 := by
        simp [c, norm_div, norm_pow, h_inner_norm_symm]
      calc
        ‖c • v‖ ^ 2 = ‖c‖ ^ 2 * ‖v‖ ^ 2 := norm_smul_sq_eq c v
        _ = (‖inner 𝕜 u v‖ / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 := by rw [h_c_norm]
        _ = ‖inner 𝕜 u v‖ ^ 2 / ‖v‖ ^ 2 := by
              field_simp [ne_of_gt hv_sq_pos]
    have h_ineq_div : ‖inner 𝕜 u v‖ ^ 2 / ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      have hw_nonneg : 0 ≤ ‖w‖ ^ 2 := by positivity
      linarith [h_pyth, h_cv_sq]
    have h_sq_ineq : ‖inner 𝕜 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
      have h1 : ‖inner 𝕜 u v‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
        rwa [div_le_iff₀ hv_sq_pos] at h_ineq_div
      linarith [show (‖u‖ * ‖v‖) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 by ring]
    have h_lhs_nonneg : 0 ≤ ‖inner 𝕜 u v‖ := norm_nonneg _
    have h_rhs_nonneg : 0 ≤ ‖u‖ * ‖v‖ := by positivity
    nlinarith

/--
Characterizes equality in the Cauchy-Schwarz inequality: `‖⟪u, v⟫_𝕜‖ = ‖u‖ * ‖v‖`
holds if and only if one of `u, v` is a scalar multiple of the other.
-/
theorem cauchy_schwarz_eq_iff
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    ‖inner 𝕜 u v‖ = ‖u‖ * ‖v‖ ↔ (∃ c : 𝕜, u = c • v) ∨ (∃ c : 𝕜, v = c • u) := by
  constructor
  · intro h_eq
    by_cases hv : v = 0
    · right
      exact ⟨0, by simp [hv]⟩
    · left
      have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hv_sq_pos : 0 < ‖v‖ ^ 2 := by positivity
      let c : 𝕜 := inner 𝕜 v u / ((‖v‖ : 𝕜) ^ 2)
      let w : V := u - c • v
      have h_decomp : u = c • v + w := by simp [w]
      have h_orth : inner 𝕜 (c • v) w = 0 := orth_decomp_inner_zero u v hv
      have h_pyth : ‖u‖ ^ 2 = ‖c • v‖ ^ 2 + ‖w‖ ^ 2 := by
        calc
          ‖u‖ ^ 2 = ‖c • v + w‖ ^ 2 := by rw [← h_decomp]
          _ = ‖c • v‖ ^ 2 + ‖w‖ ^ 2 := pythagorean_theorem (c • v) w h_orth
      have h_inner_norm_symm : ‖inner 𝕜 v u‖ = ‖inner 𝕜 u v‖ := by
        rw [← inner_conj_symm u v, RCLike.norm_conj]
      have h_cv_sq : ‖c • v‖ ^ 2 = ‖inner 𝕜 u v‖ ^ 2 / ‖v‖ ^ 2 := by
        have h_c_norm : ‖c‖ = ‖inner 𝕜 u v‖ / ‖v‖ ^ 2 := by
          simp [c, norm_div, norm_pow, h_inner_norm_symm]
        calc
          ‖c • v‖ ^ 2 = ‖c‖ ^ 2 * ‖v‖ ^ 2 := norm_smul_sq_eq c v
          _ = (‖inner 𝕜 u v‖ / ‖v‖ ^ 2) ^ 2 * ‖v‖ ^ 2 := by rw [h_c_norm]
          _ = ‖inner 𝕜 u v‖ ^ 2 / ‖v‖ ^ 2 := by
                field_simp [ne_of_gt hv_sq_pos]
      have h_eq_div : ‖inner 𝕜 u v‖ ^ 2 / ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
        rw [h_eq]
        field_simp [ne_of_gt hv_sq_pos]
      have hw_sq_zero : ‖w‖ ^ 2 = 0 := by linarith [h_pyth, h_cv_sq, h_eq_div]
      have hw_zero : w = 0 := by
        have h_norm_zero : ‖w‖ = 0 := by nlinarith [norm_nonneg w]
        exact norm_eq_zero.mp h_norm_zero
      refine ⟨c, ?_⟩
      rw [h_decomp, hw_zero, add_zero]
  · intro h_dep
    rcases h_dep with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · calc
        ‖inner 𝕜 (c • v) v‖
            = ‖starRingEnd 𝕜 c * inner 𝕜 v v‖ := by rw [inner_smul_left]
        _ = ‖starRingEnd 𝕜 c‖ * ‖inner 𝕜 v v‖ := norm_mul _ _
        _ = ‖c‖ * ‖((‖v‖ : 𝕜) ^ 2)‖ := by
              rw [RCLike.norm_conj, inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v]
        _ = ‖c‖ * ‖v‖ ^ 2 := by
              simp [norm_pow]
        _ = (‖c‖ * ‖v‖) * ‖v‖ := by ring
        _ = ‖c • v‖ * ‖v‖ := by rw [norm_smul]
    · calc
        ‖inner 𝕜 u (c • u)‖
            = ‖c * inner 𝕜 u u‖ := by rw [inner_smul_right]
        _ = ‖c‖ * ‖inner 𝕜 u u‖ := norm_mul _ _
        _ = ‖c‖ * ‖((‖u‖ : 𝕜) ^ 2)‖ := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) u]
        _ = ‖c‖ * ‖u‖ ^ 2 := by
              simp [norm_pow]
        _ = ‖u‖ * (‖c‖ * ‖u‖) := by ring
        _ = ‖u‖ * ‖c • u‖ := by rw [norm_smul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy of the Cauchy-Schwarz inequality in
`EuclideanSpace 𝕜 (Fin 2)`: `u = (1, 0)` and `v = (1, 1)` achieve strict
inequality `1 < √2`, while `u = (1, 0)` and `w = (2, 0)` achieve equality `2 = 2`.
-/
lemma cauchy_schwarz_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (u v w : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧
      ‖inner 𝕜 u v‖ < ‖u‖ * ‖v‖ ∧
      ‖inner 𝕜 u w‖ = ‖u‖ * ‖w‖ := by
  let u : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 0]
  let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![1, 1]
  let w : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [u] at h0
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [v] at h0
  have hw : w ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : EuclideanSpace 𝕜 (Fin 2) => x 0) h
    simp [w] at h0
  have h_inner_uv : ‖inner 𝕜 u v‖ = 1 := by
    simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have h_u_sq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [u, Fin.sum_univ_two]
  have h_v_sq : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_two]
    norm_num
  have h_strict : ‖inner 𝕜 u v‖ < ‖u‖ * ‖v‖ := by
    have h_prod_sq : (‖u‖ * ‖v‖) ^ 2 = 2 := by
      calc
        (‖u‖ * ‖v‖) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by ring
        _ = 1 * 2 := by rw [h_u_sq, h_v_sq]
        _ = 2 := by norm_num
    rw [h_inner_uv]
    have h_prod_nonneg : 0 ≤ ‖u‖ * ‖v‖ := mul_nonneg (norm_nonneg u) (norm_nonneg v)
    nlinarith
  have h_eq : ‖inner 𝕜 u w‖ = ‖u‖ * ‖w‖ := by
    rw [cauchy_schwarz_eq_iff]
    right
    refine ⟨(2 : 𝕜), ?_⟩
    ext i
    fin_cases i <;> simp [u, w]
  exact ⟨u, v, w, hu, hv, hw, h_strict, h_eq⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.cauchy_schwarz_inequality' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_inequality

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.cauchy_schwarz_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_eq_iff

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.cauchy_schwarz_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1
