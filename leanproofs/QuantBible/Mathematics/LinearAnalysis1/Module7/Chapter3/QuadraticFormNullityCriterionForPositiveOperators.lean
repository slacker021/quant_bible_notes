-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 3 (Positive Operators)
# Target: Proposition: Quadratic-Form Nullity Criterion for Positive Operators
# Markdown Proof: [[Proof of Quadratic-Form Nullity Criterion for Positive Operators.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7C
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a real quadratic polynomial with zero constant term that is
non-negative everywhere must have zero linear coefficient.
-/
private lemma linear_coeff_eq_zero_of_quad_nonneg
    (a b : ℝ)
    (h_quad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t) :
    b = 0 := by
  by_contra h_ne
  have h_pos_den : 0 < |a| + 1 := by positivity
  have h_den_ne : |a| + 1 ≠ 0 := ne_of_gt h_pos_den
  let t : ℝ := -b / (|a| + 1)
  have h_val : 0 ≤ a * t ^ 2 + b * t := h_quad t
  have h_a_le : a ≤ |a| := le_abs_self a
  have h_bound : a * t ^ 2 + b * t < 0 := by
    have h_sq_nonneg : 0 ≤ t ^ 2 := sq_nonneg t
    have h_step1 : a * t ^ 2 + b * t ≤ |a| * t ^ 2 + b * t := by nlinarith
    have h_step2 : |a| * t ^ 2 + b * t = -(b ^ 2 / (|a| + 1) ^ 2) := by
      dsimp only [t]
      field_simp [h_den_ne]
      ring
    have h_b2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero h_ne
    have h_den2_pos : 0 < (|a| + 1) ^ 2 := sq_pos_of_pos h_pos_den
    have h_frac_pos : 0 < b ^ 2 / (|a| + 1) ^ 2 := div_pos h_b2_pos h_den2_pos
    linarith
  linarith

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for a positive (self-adjoint and positive semidefinite) linear
operator `T` on a finite-dimensional inner product space `V` over `ℝ` or `ℂ`,
if `⟪T v, v⟫ = 0`, then `T v = 0`.
-/
theorem quadratic_form_nullity_criterion_for_positive_operators
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (v : V)
    (h_symm : T.IsSymmetric)
    (h_pos : ∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x))
    (h_zero : inner 𝕜 (T v) v = 0) :
    T v = 0 := by
  let _ : FiniteDimensional 𝕜 V := inferInstance
  -- Milestone 1: Consider the real quadratic t ↦ Re ⟪T(v + t·Tv), v + t·Tv⟫ ≥ 0.
  let a : ℝ := RCLike.re (inner 𝕜 (T (T v)) (T v))
  let b : ℝ := 2 * RCLike.re (inner 𝕜 (T v) (T v))
  have h_quad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + b * t := by
    intro t
    have h_nonneg : 0 ≤ RCLike.re (inner 𝕜 (T (v + (t : 𝕜) • T v)) (v + (t : 𝕜) • T v)) :=
      h_pos (v + (t : 𝕜) • T v)
    have h_expand :
        RCLike.re (inner 𝕜 (T (v + (t : 𝕜) • T v)) (v + (t : 𝕜) • T v))
          = a * t ^ 2 + b * t := by
      have h_lin : T (v + (t : 𝕜) • T v) = T v + (t : 𝕜) • T (T v) := by
        simp [map_add, map_smul]
      have h_sym_cross :
          RCLike.re (inner 𝕜 (T (T v)) v) = RCLike.re (inner 𝕜 (T v) (T v)) := by
        have h_eq : inner 𝕜 (T (T v)) v = inner 𝕜 (T v) (T v) := h_symm (T v) v
        exact congrArg RCLike.re h_eq
      rw [h_lin, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [map_add, h_zero, zero_add, RCLike.conj_ofReal,
                 RCLike.re_ofReal_mul, h_sym_cross]
      ring
    linarith
  -- Milestone 2: Deduce Re ⟪Tv, Tv⟫ = 0 from non-negativity of the quadratic.
  have h_b_zero : b = 0 := linear_coeff_eq_zero_of_quad_nonneg a b h_quad
  have h_re_zero : RCLike.re (inner 𝕜 (T v) (T v)) = 0 := by
    dsimp only [b] at h_b_zero
    linarith
  -- Milestone 3: Apply positive-definiteness of the inner product to conclude Tv = 0.
  have h_norm_sq : ‖T v‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜) (T v)]
    exact h_re_zero
  have h_norm_zero : ‖T v‖ = 0 := by
    nlinarith [norm_nonneg (T v)]
  exact norm_eq_zero.mp h_norm_zero

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `quadratic_form_nullity_criterion_for_positive_operators`
are jointly satisfiable on `ℝ²` by the orthogonal projection `T(x₁, x₂) = (x₁, 0)`
and the nonzero vector `v = (0, 1)`.
-/
lemma quadratic_form_nullity_criterion_for_positive_operators_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (v : EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re (inner ℝ (T x) x)) ∧
      inner ℝ (T v) v = 0 ∧
      T ≠ 0 ∧
      v ≠ 0 := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp }
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  refine ⟨T, v, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  · intro x
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, RCLike.re_to_real,
               EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, mul_zero, add_zero]
    exact mul_self_nonneg (x 0)
  · simp [T, v, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
  · intro hT
    have h1 : T (WithLp.toLp 2 ![1, 0]) = 0 := by rw [hT]; rfl
    have h2 : (T (WithLp.toLp 2 ![1, 0])) 0 = 0 := by rw [h1]; rfl
    simp [T] at h2
  · intro hv
    have h1 : v 1 = 0 := by rw [hv]; rfl
    simp [v] at h1

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.quadratic_form_nullity_criterion_for_positive_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadratic_form_nullity_criterion_for_positive_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.quadratic_form_nullity_criterion_for_positive_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadratic_form_nullity_criterion_for_positive_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3
