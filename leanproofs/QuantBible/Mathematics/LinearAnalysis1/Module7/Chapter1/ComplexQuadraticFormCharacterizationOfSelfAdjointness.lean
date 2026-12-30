import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Proposition: Complex Quadratic-Form Characterization of Self-Adjointness
# Markdown Proof: [[Proof of Complex Quadratic-Form Characterization of Self-Adjointness]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Prop. 7.21
  (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`,
  `[InnerProductSpace ℂ V]`, `[FiniteDimensional ℂ V]`, and `[Nontrivial V]`.
  Note that Mathlib's `inner ℂ` is conjugate-linear in the first slot and linear
  in the second slot; all identities used here (`⟪T* v, v⟫ = conj ⟪T v, v⟫` and
  `⟪(T - T*) v, v⟫ = ⟪T v, v⟫ - conj ⟪T v, v⟫`) are convention-invariant.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open LinearMap
open scoped InnerProductSpace ComplexConjugate

section QuadraticFormCharacterization

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]

omit [FiniteDimensional ℂ V] [Nontrivial V] in
/--
Establishes the complex quadratic-form vanishing criterion via polarization:
a linear operator `S` on a complex inner product space satisfies `⟪S v, v⟫ = 0`
for all `v` if and only if `S = 0`.
-/
private lemma complex_quadratic_form_vanishing_criterion
    (S : V →ₗ[ℂ] V) :
    (∀ v : V, inner ℂ (S v) v = 0) ↔ S = 0 := by
  constructor
  · intro h_quad
    ext u
    have h_inner_zero : ∀ w : V, inner ℂ (S u) w = 0 := by
      intro w
      have h1 : inner ℂ (S (u + w)) (u + w) = 0 := h_quad (u + w)
      have h2 : inner ℂ (S (u - w)) (u - w) = 0 := h_quad (u - w)
      have h3 : inner ℂ (S (u + Complex.I • w)) (u + Complex.I • w) = 0 :=
        h_quad (u + Complex.I • w)
      have h4 : inner ℂ (S (u - Complex.I • w)) (u - Complex.I • w) = 0 :=
        h_quad (u - Complex.I • w)
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
        inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        h_quad u, h_quad w, Complex.conj_I] at h1 h2 h3 h4
      linear_combination (1 / 4 : ℂ) * (h1 - h2 - Complex.I * (h3 - h4)) +
        ((1 / 2 : ℂ) * (⟪S u, w⟫_ℂ - ⟪S w, u⟫_ℂ)) * Complex.I_sq
    have h_self : inner ℂ (S u) (S u) = 0 := h_inner_zero (S u)
    exact inner_self_eq_zero.mp h_self
  · intro h_zero v
    simp [h_zero]

omit [Nontrivial V] in
/--
Characterizes self-adjoint operators on a nonzero finite-dimensional complex
inner product space by the reality of their quadratic form: `T = T*` if and
only if `⟪T v, v⟫` equals its complex conjugate (equivalently, lies in `ℝ`)
for every `v ∈ V`.
-/
theorem self_adjoint_iff_inner_map_self_eq_conj
    (T : V →ₗ[ℂ] V) :
    T = adjoint T ↔ ∀ v : V, inner ℂ (T v) v = conj (inner ℂ (T v) v) := by
  -- Step 1: For every v ∈ V, ⟪T* v, v⟫ = conj ⟪T v, v⟫.
  have h_adj_quad : ∀ v : V, inner ℂ (adjoint T v) v = conj (inner ℂ (T v) v) := by
    intro v
    calc
      inner ℂ (adjoint T v) v
          = conj (inner ℂ v (adjoint T v)) := (inner_conj_symm (adjoint T v) v).symm
      _ = conj (inner ℂ (T v) v) := by rw [adjoint_inner_right]
  -- Step 2: For every v ∈ V, ⟪(T - T*) v, v⟫ = ⟪T v, v⟫ - conj ⟪T v, v⟫.
  have h_diff_quad :
      ∀ v : V, inner ℂ ((T - adjoint T) v) v = inner ℂ (T v) v - conj (inner ℂ (T v) v) := by
    intro v
    calc
      inner ℂ ((T - adjoint T) v) v
          = inner ℂ (T v - adjoint T v) v := rfl
      _ = inner ℂ (T v) v - inner ℂ (adjoint T v) v := inner_sub_left (T v) (adjoint T v) v
      _ = inner ℂ (T v) v - conj (inner ℂ (T v) v) := by rw [h_adj_quad v]
  -- Step 3: Chain equivalences via the complex quadratic-form vanishing criterion.
  calc
    T = adjoint T
        ↔ T - adjoint T = 0 := sub_eq_zero.symm
    _ ↔ ∀ v : V, inner ℂ ((T - adjoint T) v) v = 0 :=
        (complex_quadratic_form_vanishing_criterion (T - adjoint T)).symm
    _ ↔ ∀ v : V, inner ℂ (T v) v - conj (inner ℂ (T v) v) = 0 := by
        simp_rw [h_diff_quad]
    _ ↔ ∀ v : V, inner ℂ (T v) v = conj (inner ℂ (T v) v) := by
        simp_rw [sub_eq_zero]

omit [Nontrivial V] in
/--
Expresses the same characterization in terms of membership in the real numbers:
`T = T*` if and only if for every `v ∈ V`, there exists `r : ℝ` such that
`⟪T v, v⟫ = (r : ℂ)`.
-/
theorem self_adjoint_iff_inner_map_self_real
    (T : V →ₗ[ℂ] V) :
    T = adjoint T ↔ ∀ v : V, ∃ r : ℝ, inner ℂ (T v) v = (r : ℂ) := by
  rw [self_adjoint_iff_inner_map_self_eq_conj T]
  constructor
  · intro h v
    have h_conj : conj (inner ℂ (T v) v) = inner ℂ (T v) v := (h v).symm
    exact ⟨(inner ℂ (T v) v).re, (Complex.conj_eq_iff_re.mp h_conj).symm⟩
  · intro h v
    rcases h v with ⟨r, hr⟩
    rw [hr, Complex.conj_ofReal]

end QuadraticFormCharacterization

/--
Certifies that the standing hypotheses are jointly satisfied on the nonzero
finite-dimensional complex inner product space `ℂ²` (`EuclideanSpace ℂ (Fin 2)`)
with the non-zero self-adjoint operator `T(z₁, z₂) = (2z₁ + iz₂, -iz₁ + 3z₂)`.
-/
lemma self_adjoint_iff_inner_map_self_real_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      T ≠ 0 ∧
      T = adjoint T ∧
      (∀ v : EuclideanSpace ℂ (Fin 2), ∃ r : ℝ, inner ℂ (T v) v = (r : ℂ)) := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z =>
        WithLp.toLp 2 (fun i : Fin 2 =>
          if i = 0 then 2 * z 0 + Complex.I * z 1
          else -Complex.I * z 0 + 3 * z 1)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }
  have h_ne_zero : T ≠ 0 := by
    intro h0
    have h_eval : T (WithLp.toLp 2 ![1, 0]) = 0 := by simp [h0]
    have h_coord : (T (WithLp.toLp 2 ![1, 0])) 0 = 0 := by simp [h_eval]
    simp [T] at h_coord
  have h_real : ∀ v : EuclideanSpace ℂ (Fin 2), ∃ r : ℝ, inner ℂ (T v) v = (r : ℂ) := by
    intro v
    have h_eq : inner ℂ (T v) v = conj (inner ℂ (T v) v) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, T,
        RCLike.star_def, Complex.conj_I, map_ofNat]
      ring
    exact ⟨(inner ℂ (T v) v).re, (Complex.conj_eq_iff_re.mp h_eq.symm).symm⟩
  have h_sa : T = adjoint T := (self_adjoint_iff_inner_map_self_real T).mpr h_real
  exact ⟨T, h_ne_zero, h_sa, h_real⟩

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.self_adjoint_iff_inner_map_self_eq_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_iff_inner_map_self_eq_conj

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.self_adjoint_iff_inner_map_self_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_iff_inner_map_self_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.self_adjoint_iff_inner_map_self_real_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_adjoint_iff_inner_map_self_real_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
