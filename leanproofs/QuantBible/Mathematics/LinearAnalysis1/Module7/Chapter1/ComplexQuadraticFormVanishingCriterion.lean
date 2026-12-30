-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Theorem: Complex Quadratic-Form Vanishing Criterion
# Markdown Proof: [[Proof of Complex Quadratic-Form Vanishing Criterion]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, Theorem 7.14
# Signature Fidelity Note: The theorem states the equivalence `T = 0 ↔ ∀ v : V, ⟪T v, v⟫_ℂ = 0`
  for a linear operator `T : V →ₗ[ℂ] V` on a complex inner product space `V`.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V] [InnerProductSpace ℂ V]`.
  Finite-dimensionality and nontriviality are omitted as they are not required by the proof.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module7.Chapter1

open scoped ComplexConjugate

-- Zone 4: Private Algebraic Helper Lemmas
/--
Derives the complex polarization identity for a linear operator on a complex
inner product space, using Mathlib's convention of conjugate-linearity in the
first slot and linearity in the second slot.
-/
private lemma complex_operator_polarization
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    (T : V →ₗ[ℂ] V)
    (u w : V) :
    4 * inner ℂ (T u) w =
      (inner ℂ (T (u + w)) (u + w) - inner ℂ (T (u - w)) (u - w))
        - Complex.I * (inner ℂ (T (u + Complex.I • w)) (u + Complex.I • w)
          - inner ℂ (T (u - Complex.I • w)) (u - Complex.I • w)) := by
  have h1 : inner ℂ (T (u + w)) (u + w) =
      inner ℂ (T u) u + inner ℂ (T u) w + inner ℂ (T w) u + inner ℂ (T w) w := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    ring
  have h2 : inner ℂ (T (u - w)) (u - w) =
      inner ℂ (T u) u - inner ℂ (T u) w - inner ℂ (T w) u + inner ℂ (T w) w := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  have h3 : inner ℂ (T (u + Complex.I • w)) (u + Complex.I • w) =
      inner ℂ (T u) u + Complex.I * inner ℂ (T u) w - Complex.I * inner ℂ (T w) u
        + inner ℂ (T w) w := by
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  have h4 : inner ℂ (T (u - Complex.I • w)) (u - Complex.I • w) =
      inner ℂ (T u) u - Complex.I * inner ℂ (T u) w + Complex.I * inner ℂ (T w) u
        + inner ℂ (T w) w := by
    rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
  rw [h1, h2, h3, h4]
  ring_nf
  simp [Complex.I_sq]
  ring

-- Zone 5: Primary Target Theorem
/--
Characterizes the zero linear operator on a complex inner product space by the
vanishing of its associated quadratic form.
-/
theorem complex_quadratic_form_vanishing_criterion
    {V : Type*}
    [NormedAddCommGroup V]
    [InnerProductSpace ℂ V]
    (T : V →ₗ[ℂ] V) :
    T = 0 ↔ ∀ v : V, inner ℂ (T v) v = 0 := by
  constructor
  · -- Sufficiency: `T = 0` implies `inner ℂ (T v) v = 0` for all `v ∈ V`.
    intro hT v
    rw [hT]
    exact inner_zero_left v
  · -- Necessity: `inner ℂ (T v) v = 0` for all `v ∈ V` implies `T = 0`.
    intro h_quad
    -- Milestone 1: Complex polarization implies `inner ℂ (T u) w = 0` for all `u, w ∈ V`.
    have h_sesq : ∀ u w : V, inner ℂ (T u) w = 0 := by
      intro u w
      have h_pol := complex_operator_polarization T u w
      rw [h_quad (u + w), h_quad (u - w),
        h_quad (u + Complex.I • w), h_quad (u - Complex.I • w)] at h_pol
      have h_four : (4 : ℂ) * inner ℂ (T u) w = 0 := by
        simpa using h_pol
      exact (mul_eq_zero.mp h_four).resolve_left (by norm_num)
    -- Milestone 2: Instantiate `w := T u` and apply definiteness of the inner product.
    ext u
    have h_self : inner ℂ (T u) (T u) = 0 := h_sesq u (T u)
    exact inner_self_eq_zero.mp h_self

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that there exists a nonzero finite-dimensional complex inner product
space and a nonzero linear operator for which the quadratic form does not vanish
identically, matching the explicit witness on `ℂ²`.
-/
lemma complex_quadratic_form_vanishing_criterion_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (v : EuclideanSpace ℂ (Fin 2)),
      T ≠ 0 ∧ inner ℂ (T v) v ≠ 0 := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then z 0 else 0)
      map_add' := by
        intro x y
        ext i
        fin_cases i <;> simp
      map_smul' := by
        intro c x
        ext i
        fin_cases i <;> simp }
  let e0 : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (1 : ℂ) else 0)
  have h_val : inner ℂ (T e0) e0 = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [T, e0, dotProduct]
  have h_ne_zero : inner ℂ (T e0) e0 ≠ 0 := by
    rw [h_val]
    norm_num
  have hT_ne_zero : T ≠ 0 := by
    intro hT
    apply h_ne_zero
    rw [hT]
    exact inner_zero_left e0
  exact ⟨T, e0, hT_ne_zero, h_ne_zero⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module7.Chapter1.complex_quadratic_form_vanishing_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_quadratic_form_vanishing_criterion

/--
info: 'QuantBible.LinearAnalysis1.Module7.Chapter1.complex_quadratic_form_vanishing_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms complex_quadratic_form_vanishing_criterion_witness

end QuantBible.LinearAnalysis1.Module7.Chapter1
