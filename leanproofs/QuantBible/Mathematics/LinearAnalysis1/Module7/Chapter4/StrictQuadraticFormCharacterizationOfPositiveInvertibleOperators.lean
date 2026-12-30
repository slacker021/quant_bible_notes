-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.QuadraticFormNullityCriterionForPositiveOperators

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 4
  (Isometries, Unitary Operators, and Matrix Factorization)
# Target: Proposition: Strict Quadratic-Form Characterization of Positive Invertible Operators
# Markdown Proof:
  [[Proof of Strict Quadratic-Form Characterization of Positive Invertible Operators.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7C
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a symmetric operator has a zero imaginary part in its quadratic form,
so vanishing of the real part implies vanishing of the inner product.
-/
private lemma inner_eq_zero_of_isSymmetric_re_eq_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (v : V)
    (h_symm : T.IsSymmetric)
    (h_re : RCLike.re (inner 𝕜 (T v) v) = 0) :
    inner 𝕜 (T v) v = 0 := by
  have h_conj : starRingEnd 𝕜 (inner 𝕜 (T v) v) = inner 𝕜 (T v) v := by
    calc
      starRingEnd 𝕜 (inner 𝕜 (T v) v) = inner 𝕜 v (T v) := inner_conj_symm v (T v)
      _ = inner 𝕜 (T v) v := (h_symm v v).symm
  have h_im_neg : -RCLike.im (inner 𝕜 (T v) v) = RCLike.im (inner 𝕜 (T v) v) := by
    rw [← RCLike.conj_im]
    exact congrArg RCLike.im h_conj
  have h_im : RCLike.im (inner 𝕜 (T v) v) = 0 := by linarith
  exact RCLike.ext (by simpa using h_re) (by simpa using h_im)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a self-adjoint linear operator `T` on a finite-dimensional inner
product space `V` over `ℝ` or `ℂ` is positive and invertible (bijective) if and
only if `Re ⟪T v, v⟫ > 0` for every nonzero vector `v ∈ V`.
-/
theorem strict_quadratic_form_characterization_of_positive_invertible_operators
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_symm : T.IsSymmetric) :
    ((∀ x : V, 0 ≤ RCLike.re (inner 𝕜 (T x) x)) ∧ Function.Bijective T) ↔
      (∀ v : V, v ≠ 0 → 0 < RCLike.re (inner 𝕜 (T v) v)) := by
  constructor
  · -- Forward direction: positive invertibility implies strict positivity of the quadratic form.
    rintro ⟨h_pos, h_bij⟩ v hv
    have h_nonneg : 0 ≤ RCLike.re (inner 𝕜 (T v) v) := h_pos v
    have h_ne_zero : RCLike.re (inner 𝕜 (T v) v) ≠ 0 := by
      intro h_re_zero
      have h_inner_zero : inner 𝕜 (T v) v = 0 :=
        inner_eq_zero_of_isSymmetric_re_eq_zero T v h_symm h_re_zero
      have h_Tv_zero : T v = 0 :=
        Chapter3.quadratic_form_nullity_criterion_for_positive_operators T v h_symm h_pos
          h_inner_zero
      have h_v_zero : v = 0 := h_bij.injective (by simpa [map_zero] using h_Tv_zero)
      exact hv h_v_zero
    exact lt_of_le_of_ne h_nonneg h_ne_zero.symm
  · -- Reverse direction: strict positivity implies positivity and bijectivity.
    intro h_strict
    constructor
    · -- Milestone 1: Positivity of `T` on all of `V`.
      intro x
      by_cases hx : x = 0
      · subst hx
        simp
      · exact le_of_lt (h_strict x hx)
    · -- Milestone 2: Injectivity, hence bijectivity in finite dimension.
      have h_inj : Function.Injective T := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        by_contra h_ne
        have h_pos_val : 0 < RCLike.re (inner 𝕜 (T v) v) := h_strict v h_ne
        rw [hv, inner_zero_left, map_zero] at h_pos_val
        exact lt_irrefl 0 h_pos_val
      have h_surj : Function.Surjective T := LinearMap.injective_iff_surjective.mp h_inj
      exact ⟨h_inj, h_surj⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that both sides of
`strict_quadratic_form_characterization_of_positive_invertible_operators` are
jointly satisfied on `ℝ²` by `T(x₁, x₂) = (2x₁, 3x₂)`.
-/
lemma strict_quadratic_form_characterization_of_positive_invertible_operators_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re (inner ℝ (T x) x)) ∧
      Function.Bijective T ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < RCLike.re (inner ℝ (T v) v)) ∧
      T ≠ 0 := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 ![2 * x 0, 3 * x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }
  have h_symm : T.IsSymmetric := by
    intro x y
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
    ring
  have h_strict : ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < RCLike.re (inner ℝ (T v) v) := by
    intro v hv
    have h_quad : RCLike.re (inner ℝ (T v) v) = 2 * (v 0) ^ 2 + 3 * (v 1) ^ 2 := by
      simp [T, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]
      ring
    rw [h_quad]
    have h_coord : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h_all
      push Not at h_all
      apply hv
      ext i
      fin_cases i
      · exact h_all.1
      · exact h_all.2
    rcases h_coord with h0 | h1
    · have : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero h0
      nlinarith [sq_nonneg (v 1)]
    · have : 0 < (v 1) ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (v 0)]
  have h_pos_bij : (∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re (inner ℝ (T x) x)) ∧
      Function.Bijective T :=
    (strict_quadratic_form_characterization_of_positive_invertible_operators T h_symm).mpr h_strict
  have h_ne_zero : T ≠ 0 := by
    intro hT
    have h1 : (T (WithLp.toLp 2 ![1, 0])) 0 = 0 := by rw [hT]; rfl
    simp [T] at h1
  exact ⟨T, h_symm, h_pos_bij.1, h_pos_bij.2, h_strict, h_ne_zero⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.strict_quadratic_form_characterization_of_positive_invertible_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_quadratic_form_characterization_of_positive_invertible_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.strict_quadratic_form_characterization_of_positive_invertible_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms strict_quadratic_form_characterization_of_positive_invertible_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4
