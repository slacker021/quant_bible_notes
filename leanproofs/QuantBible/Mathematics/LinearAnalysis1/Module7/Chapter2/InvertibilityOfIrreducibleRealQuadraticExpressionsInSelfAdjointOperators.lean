-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 2 - The Spectral Theorem
# Target: Theorem: Invertibility of Irreducible Real Quadratic Expressions in Self-Adjoint Operators
# Markdown Proof:
  [[Proof of Invertibility of Irreducible Real Quadratic Expressions in Self-Adjoint Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024, Lemma 7.21
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

open scoped InnerProductSpace

-- Zone 5: Primary Target Theorem
/--
Establishes that for any self-adjoint linear operator `T` on a finite-dimensional
inner product space `V` over `ℝ` or `ℂ`, and any real scalars `b, c` with
`b ^ 2 < 4 * c`, the quadratic operator `T ^ 2 + b • T + c • id` is bijective
(and therefore invertible).
-/
theorem invertibility_of_irreducible_real_quadratic_expressions_in_self_adjoint_operators
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (b c : ℝ)
    (h_sa : T.IsSymmetric)
    (h_disc : b ^ 2 < 4 * c) :
    Function.Bijective
      (T ^ 2 + (b : 𝕜) • T + (c : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V) : V →ₗ[𝕜] V) := by
  let Q : V →ₗ[𝕜] V := T ^ 2 + (b : 𝕜) • T + (c : 𝕜) • (LinearMap.id : V →ₗ[𝕜] V)
  -- Milestone 1: Establish injectivity via strict positivity of `re ⟪Q v, v⟫` for nonzero `v`.
  have h_inj : Function.Injective Q := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra h_ne
    -- Compute the real part of the quadratic form using self-adjointness of `T`.
    have h_inner_eq :
        RCLike.re ⟪Q v, v⟫_𝕜 =
          ‖T v‖ ^ 2 + b * RCLike.re ⟪T v, v⟫_𝕜 + c * ‖v‖ ^ 2 := by
      have h_expand :
          Q v = T (T v) + (b : 𝕜) • T v + (c : 𝕜) • v := by
        simp [Q, sq]
      rw [h_expand, inner_add_left, inner_add_left, inner_smul_left, inner_smul_left]
      have h_t2 : ⟪T (T v), v⟫_𝕜 = ⟪T v, T v⟫_𝕜 := h_sa (T v) v
      rw [h_t2]
      have h_re_add :
          RCLike.re (⟪T v, T v⟫_𝕜 + (starRingEnd 𝕜) (b : 𝕜) * ⟪T v, v⟫_𝕜 +
              (starRingEnd 𝕜) (c : 𝕜) * ⟪v, v⟫_𝕜) =
            RCLike.re ⟪T v, T v⟫_𝕜 + b * RCLike.re ⟪T v, v⟫_𝕜 + c * RCLike.re ⟪v, v⟫_𝕜 := by
        simp [map_add, RCLike.conj_ofReal]
      rw [h_re_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq]
    -- Apply Cauchy-Schwarz to lower-bound the cross term.
    have h_cs : |RCLike.re ⟪T v, v⟫_𝕜| ≤ ‖T v‖ * ‖v‖ := by
      calc
        |RCLike.re ⟪T v, v⟫_𝕜| ≤ ‖⟪T v, v⟫_𝕜‖ := RCLike.abs_re_le_norm ⟪T v, v⟫_𝕜
        _ ≤ ‖T v‖ * ‖v‖ := norm_inner_le_norm (T v) v
    have h_cross : -|b| * (‖T v‖ * ‖v‖) ≤ b * RCLike.re ⟪T v, v⟫_𝕜 := by
      have h1 : |b * RCLike.re ⟪T v, v⟫_𝕜| ≤ |b| * (‖T v‖ * ‖v‖) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h_cs (abs_nonneg b)
      linarith [neg_abs_le (b * RCLike.re ⟪T v, v⟫_𝕜)]
    -- Complete the square to obtain strict positivity.
    have h_v_pos : 0 < ‖v‖ ^ 2 := by
      have h_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr h_ne
      positivity
    have h_quad_pos : 0 < RCLike.re ⟪Q v, v⟫_𝕜 := by
      rw [h_inner_eq]
      have h_sq_nonneg : 0 ≤ (‖T v‖ - |b| / 2 * ‖v‖) ^ 2 := sq_nonneg _
      have h_disc_pos : 0 < c - b ^ 2 / 4 := by linarith
      have h_rem_pos : 0 < (c - b ^ 2 / 4) * ‖v‖ ^ 2 := mul_pos h_disc_pos h_v_pos
      have h_abs_sq : |b| ^ 2 = b ^ 2 := sq_abs b
      nlinarith
    -- Contradict `Q v = 0`.
    have h_zero : RCLike.re ⟪Q v, v⟫_𝕜 = 0 := by
      rw [hv, inner_zero_left, map_zero]
    linarith
  -- Milestone 2: Upgrade injectivity to bijectivity on a finite-dimensional space.
  exact ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of
`invertibility_of_irreducible_real_quadratic_expressions_in_self_adjoint_operators`
are jointly satisfiable on `ℝ²` by the reflection operator `(x₁, x₂) ↦ (x₁, -x₂)`
with `b = 0` and `c = 1`.
-/
lemma invertibility_of_irreducible_real_quadratic_expressions_in_self_adjoint_operators_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (b c : ℝ),
      T.IsSymmetric ∧
      b ^ 2 < 4 * c ∧
      Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      (∃ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 ∧ T v ≠ v) := by
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x =>
        WithLp.equiv 2 (Fin 2 → ℝ) |>.symm fun i =>
          if i = 0 then x 0 else -x 1
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [add_comm]
      map_smul' := fun r x => by
        ext i
        fin_cases i <;> simp }
  refine ⟨T, 0, 1, ?_, by norm_num, inferInstance, ?_⟩
  · intro x y
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  · refine ⟨e1, ?_, ?_⟩
    · intro h
      have h1 : (e1 : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by rw [h]; rfl
      simp [e1] at h1
    · intro h
      have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
      simp [T, e1] at h1
      norm_num at h1

-- Zone 7: Guarded Axiom Inspection
set_option linter.style.longLine false in
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.invertibility_of_irreducible_real_quadratic_expressions_in_self_adjoint_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertibility_of_irreducible_real_quadratic_expressions_in_self_adjoint_operators

set_option linter.style.longLine false in
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.invertibility_of_irreducible_real_quadratic_expressions_in_self_adjoint_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invertibility_of_irreducible_real_quadratic_expressions_in_self_adjoint_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
