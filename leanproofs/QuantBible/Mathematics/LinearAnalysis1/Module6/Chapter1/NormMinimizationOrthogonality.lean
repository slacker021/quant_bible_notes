-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.PythagoreanTheorem

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 1
# Target: Theorem: Norm-Minimization Characterization of Orthogonality
# Markdown Proof: [[Proof of Norm-Minimization Characterization of Orthogonality]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` captures `𝔽 ∈ {ℝ, ℂ}`,
  and `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]` captures an arbitrary
  (not necessarily finite-dimensional) inner product space over `𝔽` with induced norm.
  Mathlib's `inner 𝕜` is conjugate-linear in the first slot and linear in the second,
  so in the reverse direction we take `a₀ = -starRingEnd 𝕜 (inner 𝕜 u v) / (‖v‖ : 𝕜) ^ 2`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that orthogonality `⟪u, v⟫_𝕜 = 0` is preserved under scalar multiplication
of the second argument: `⟪u, a • v⟫_𝕜 = 0`.
-/
private lemma orthogonal_smul_right
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {u v : V}
    (h_orth : inner 𝕜 u v = 0)
    (a : 𝕜) :
    inner 𝕜 u (a • v) = 0 := by
  rw [inner_smul_right, h_orth, mul_zero]

-- Zone 5: Primary Target Theorems
/--
Establishes the norm-minimization characterization of orthogonality in an arbitrary
inner product space over `ℝ` or `ℂ`:
`⟪u, v⟫_𝕜 = 0 ↔ ∀ a : 𝕜, ‖u‖ ≤ ‖u + a • v‖`.
-/
theorem norm_minimization_iff_orthogonal
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) :
    inner 𝕜 u v = 0 ↔ ∀ a : 𝕜, ‖u‖ ≤ ‖u + a • v‖ := by
  constructor
  -- Forward direction: `⟪u, v⟫_𝕜 = 0 → ∀ a : 𝕜, ‖u‖ ≤ ‖u + a • v‖`.
  · intro h_orth a
    have h_orth_a : inner 𝕜 u (a • v) = 0 := orthogonal_smul_right h_orth a
    have h_pyth : ‖u + a • v‖ ^ 2 = ‖u‖ ^ 2 + ‖a • v‖ ^ 2 :=
      pythagorean_theorem (𝕜 := 𝕜) u (a • v) h_orth_a
    have h_sq_le : ‖u‖ ^ 2 ≤ ‖u + a • v‖ ^ 2 := by
      rw [h_pyth]
      linarith [sq_nonneg ‖a • v‖]
    nlinarith [norm_nonneg u, norm_nonneg (u + a • v)]
  -- Reverse direction: `(∀ a : 𝕜, ‖u‖ ≤ ‖u + a • v‖) → ⟪u, v⟫_𝕜 = 0`.
  · intro h_min
    by_cases hv : v = 0
    · rw [hv, inner_zero_right]
    · have h_v_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
      have h_v_ne : (‖v‖ : 𝕜) ^ 2 ≠ 0 := by
        exact_mod_cast (ne_of_gt h_v_pos)
      let a₀ : 𝕜 := -(starRingEnd 𝕜 (inner 𝕜 u v)) / ((‖v‖ : 𝕜) ^ 2)
      have h_le : ‖u‖ ≤ ‖u + a₀ • v‖ := h_min a₀
      have h_sq_le : ‖u‖ ^ 2 ≤ ‖u + a₀ • v‖ ^ 2 := by
        nlinarith [norm_nonneg u, norm_nonneg (u + a₀ • v)]
      have h_expand_K :
          ((‖u + a₀ • v‖ : 𝕜) ^ 2) =
            ((‖u‖ : 𝕜) ^ 2) -
              ((‖inner 𝕜 u v‖ : 𝕜) ^ 2) / ((‖v‖ : 𝕜) ^ 2) := by
        have h_mul_conj :
            starRingEnd 𝕜 (inner 𝕜 u v) * inner 𝕜 u v = (‖inner 𝕜 u v‖ : 𝕜) ^ 2 := by
          rw [RCLike.conj_mul]
        have h_mul_conj' :
            inner 𝕜 u v * starRingEnd 𝕜 (inner 𝕜 u v) = (‖inner 𝕜 u v‖ : 𝕜) ^ 2 := by
          rw [mul_comm, h_mul_conj]
        have h_a0_conj :
            starRingEnd 𝕜 a₀ = -(inner 𝕜 u v) / ((‖v‖ : 𝕜) ^ 2) := by
          simp [a₀, map_div₀, map_neg, map_pow, RCLike.conj_ofReal]
        have h_a0_sq :
            starRingEnd 𝕜 a₀ * a₀ = ((‖inner 𝕜 u v‖ : 𝕜) ^ 2) / ((‖v‖ : 𝕜) ^ 2) ^ 2 := by
          rw [h_a0_conj]
          simp only [a₀]
          field_simp [h_v_ne]
          rw [h_mul_conj']
        calc
          ((‖u + a₀ • v‖ : 𝕜) ^ 2)
              = inner 𝕜 (u + a₀ • v) (u + a₀ • v) :=
                  (inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (u + a₀ • v)).symm
          _ = inner 𝕜 u (u + a₀ • v) + inner 𝕜 (a₀ • v) (u + a₀ • v) :=
                  inner_add_left u (a₀ • v) (u + a₀ • v)
          _ = (inner 𝕜 u u + inner 𝕜 u (a₀ • v)) +
                (inner 𝕜 (a₀ • v) u + inner 𝕜 (a₀ • v) (a₀ • v)) := by
                  rw [inner_add_right u u (a₀ • v), inner_add_right (a₀ • v) u (a₀ • v)]
          _ = inner 𝕜 u u + a₀ * inner 𝕜 u v +
                starRingEnd 𝕜 a₀ * inner 𝕜 v u +
                (starRingEnd 𝕜 a₀ * a₀) * inner 𝕜 v v := by
                  rw [inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right]
                  ring
          _ = ((‖u‖ : 𝕜) ^ 2) + a₀ * inner 𝕜 u v +
                starRingEnd 𝕜 a₀ * starRingEnd 𝕜 (inner 𝕜 u v) +
                (starRingEnd 𝕜 a₀ * a₀) * ((‖v‖ : 𝕜) ^ 2) := by
                  rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) u,
                      inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) v,
                      ← inner_conj_symm v u]
          _ = ((‖u‖ : 𝕜) ^ 2) -
                ((‖inner 𝕜 u v‖ : 𝕜) ^ 2) / ((‖v‖ : 𝕜) ^ 2) := by
                  rw [h_a0_sq, h_a0_conj]
                  simp only [a₀]
                  field_simp [h_v_ne]
                  rw [h_mul_conj]
                  ring
      have h_expand :
          ‖u + a₀ • v‖ ^ 2 = ‖u‖ ^ 2 - ‖inner 𝕜 u v‖ ^ 2 / ‖v‖ ^ 2 := by
        exact_mod_cast h_expand_K
      have h_frac_le : ‖inner 𝕜 u v‖ ^ 2 / ‖v‖ ^ 2 ≤ 0 := by
        linarith
      have h_num_le : ‖inner 𝕜 u v‖ ^ 2 ≤ 0 := by
        have h_mul := mul_le_mul_of_nonneg_right h_frac_le (le_of_lt h_v_pos)
        field_simp [ne_of_gt h_v_pos] at h_mul
        linarith
      have h_norm_sq_zero : ‖inner 𝕜 u v‖ ^ 2 = 0 :=
        le_antisymm h_num_le (sq_nonneg _)
      have h_norm_zero : ‖inner 𝕜 u v‖ = 0 := by
        nlinarith [norm_nonneg (inner 𝕜 u v)]
      exact norm_eq_zero.mp h_norm_zero

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `norm_minimization_iff_orthogonal` are jointly
satisfiable by explicit nonzero orthogonal vectors `u = (1, 0)` and `v = (0, 1)`
in `EuclideanSpace 𝕜 (Fin 2)` for any `𝕜 ∈ {ℝ, ℂ}`.
-/
lemma norm_minimization_witness
    {𝕜 : Type*} [RCLike 𝕜] :
    ∃ (u v : EuclideanSpace 𝕜 (Fin 2)),
      u ≠ 0 ∧
      v ≠ 0 ∧
      inner 𝕜 u v = 0 ∧
      ∀ a : 𝕜, ‖u‖ ≤ ‖u + a • v‖ := by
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
  have h_orth : inner 𝕜 u v = 0 := by
    simp [u, v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  exact ⟨u, v, hu, hv, h_orth, (norm_minimization_iff_orthogonal u v).mp h_orth⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.norm_minimization_iff_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_minimization_iff_orthogonal

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.norm_minimization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_minimization_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1
