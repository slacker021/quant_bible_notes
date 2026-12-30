/-
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Theorem: Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators
# Markdown Proof: [[Proof of Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`,
  `[FiniteDimensional 𝕜 V]`, and `[RCLike 𝕜]` (capturing `𝕜 ∈ {ℝ, ℂ}`).
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; canonical Mathlib inner product space types are used directly.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Derives the real polarization identity for a symmetric linear operator:
`4 * ⟪T u, w⟫ = ⟪T (u + w), u + w⟫ - ⟪T (u - w), u - w⟫`.
-/
private lemma real_polarization_symmetric
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →ₗ[ℝ] V)
    (h_sym : ∀ u w : V, inner ℝ (T w) u = inner ℝ (T u) w)
    (u w : V) :
    4 * inner ℝ (T u) w =
      inner ℝ (T (u + w)) (u + w) - inner ℝ (T (u - w)) (u - w) := by
  have h_add :
      inner ℝ (T (u + w)) (u + w) =
        inner ℝ (T u) u + inner ℝ (T u) w + inner ℝ (T w) u + inner ℝ (T w) w := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have h_sub :
      inner ℝ (T (u - w)) (u - w) =
        inner ℝ (T u) u - inner ℝ (T u) w - inner ℝ (T w) u + inner ℝ (T w) w := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have h_swap : inner ℝ (T w) u = inner ℝ (T u) w := h_sym u w
  linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the real quadratic-form vanishing criterion for self-adjoint operators:
a self-adjoint operator `T` on a real finite-dimensional inner product space satisfies
`⟪T v, v⟫ = 0` for all `v` if and only if `T = 0`.
-/
theorem real_quadratic_form_vanishing_self_adjoint
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (T : V →ₗ[ℝ] V)
    (h_sa : T.IsSymmetric) :
    (∀ v : V, inner ℝ (T v) v = 0) ↔ T = 0 := by
  constructor
  · intro h_vanish
    -- Milestone 1: Deduce `⟪T w, u⟫ = ⟪T u, w⟫` from self-adjointness and real symmetry.
    have h_sym : ∀ u w : V, inner ℝ (T w) u = inner ℝ (T u) w := by
      intro u w
      calc
        inner ℝ (T w) u = inner ℝ w (T u) := h_sa w u
        _ = inner ℝ (T u) w := real_inner_comm (T u) w
    -- Milestone 2: Apply the real polarization identity to show `⟪T u, w⟫ = 0`.
    have h_zero_inner : ∀ u w : V, inner ℝ (T u) w = 0 := by
      intro u w
      have h_pol := real_polarization_symmetric T h_sym u w
      have h_plus : inner ℝ (T (u + w)) (u + w) = 0 := h_vanish (u + w)
      have h_minus : inner ℝ (T (u - w)) (u - w) = 0 := h_vanish (u - w)
      linarith
    -- Milestone 3: Set `w = T u` and invoke definiteness of the inner product.
    ext u
    have h_self : inner ℝ (T u) (T u) = 0 := h_zero_inner u (T u)
    exact inner_self_eq_zero.mp h_self
  · intro h_zero v
    simp [h_zero]

/--
Establishes the complex quadratic-form vanishing criterion for linear operators:
an operator `T` on a complex finite-dimensional inner product space satisfies
`⟪T v, v⟫ = 0` for all `v` if and only if `T = 0`.
-/
theorem complex_quadratic_form_vanishing_self_adjoint
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    (∀ v : V, inner ℂ (T v) v = 0) ↔ T = 0 := by
  constructor
  · intro h_vanish
    ext u
    have h_zero_inner : ∀ w : V, inner ℂ (T u) w = 0 := by
      intro w
      -- Complex polarization identity recovers `4 * ⟪T u, w⟫` from quadratic-form evaluations.
      have h_pol :
          4 * inner ℂ (T u) w =
            inner ℂ (T (u + w)) (u + w) - inner ℂ (T (u - w)) (u - w) -
              Complex.I * inner ℂ (T (u + Complex.I • w)) (u + Complex.I • w) +
              Complex.I * inner ℂ (T (u - Complex.I • w)) (u - Complex.I • w) := by
        simp only [map_add, map_sub, map_smul,
          inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
          inner_smul_left, inner_smul_right, Complex.conj_I]
        ring_nf
        simp [Complex.I_sq]
        ring
      rw [h_vanish (u + w), h_vanish (u - w),
        h_vanish (u + Complex.I • w), h_vanish (u - Complex.I • w)] at h_pol
      simp only [sub_zero, mul_zero, add_zero] at h_pol
      have h_four : (4 : ℂ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp h_pol).resolve_left h_four
    exact inner_self_eq_zero.mp (h_zero_inner (T u))
  · intro h_zero v
    simp [h_zero]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `real_quadratic_form_vanishing_self_adjoint` are jointly
satisfiable by the nonzero self-adjoint reflection `T(x₁, x₂) = (x₁, -x₂)` on `ℝ²`.
-/
lemma real_quadratic_form_vanishing_self_adjoint_witness :
    ∃ T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      T ≠ 0 ∧
      inner ℝ (T (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) ≠ 0 := by
  let T : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun v => WithLp.equiv 2 (Fin 2 → ℝ) |>.symm
        (fun i => if i = 0 then v 0 else -v 1)
      map_add' := by
        intro u v
        ext i
        fin_cases i
        · simp
        · simp; ring
      map_smul' := by
        intro c v
        ext i
        fin_cases i <;> simp }
  refine ⟨T, ?_, ?_, ?_⟩
  · intro u v
    simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  · intro h_zero
    have h_val := congrArg (fun f => f (EuclideanSpace.single 0 1) 0) h_zero
    simp [T] at h_val
  · simp [T, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.real_quadratic_form_vanishing_self_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_quadratic_form_vanishing_self_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.complex_quadratic_form_vanishing_self_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_quadratic_form_vanishing_self_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.real_quadratic_form_vanishing_self_adjoint_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_quadratic_form_vanishing_self_adjoint_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
