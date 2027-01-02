-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 9 - Multilinearity and Determinants / Chapter 1
# Target: Proposition: Coordinate Representation of Quadratic Forms on F^n
# Markdown Proof: [[Proof of Coordinate Representation of Quadratic Forms on Fn]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., Chapter 10
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` is generalized from `{ℝ, ℂ}` to any `[Field F]`, since the proof
  uses only field linearity and commutativity of multiplication.
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1

open scoped BigOperators

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; uses Mathlib's `LinearMap.BilinForm` directly.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expresses a coordinate vector `x : Fin n → F` as a linear combination of the
standard basis vectors `Pi.single j 1`.
-/
private lemma vec_eq_sum_single {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) :
    x = ∑ j : Fin n, x j • (Pi.single j (1 : F) : Fin n → F) := by
  ext i
  have h := map_sum (Pi.evalAddMonoidHom (fun _ : Fin n => F) i)
    (fun j : Fin n => x j • (Pi.single j (1 : F) : Fin n → F)) Finset.univ
  simp only [Pi.evalAddMonoidHom_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h
  simpa using h.symm

/--
Constructs the bilinear form on `Fin n → F` associated with a coefficient
matrix `A : Fin n → Fin n → F`.
-/
private def bilinOfMatrix {F : Type*} [Field F] {n : ℕ} (A : Fin n → Fin n → F) :
    LinearMap.BilinForm F (Fin n → F) :=
  LinearMap.mk₂ F (fun x y => ∑ k : Fin n, ∑ j : Fin n, A j k * x j * y k)
    (fun x x' y => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun x y y' => by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring)
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      ring)

-- Zone 5: Primary Target Theorem
/--
A function `q : (Fin n → F) → F` is a quadratic form (i.e., `q x = β x x` for some
bilinear form `β`) if and only if there exist scalars `A j k : F` such that
`q x = ∑ k, ∑ j, A j k * x j * x k` for all `x : Fin n → F`.
-/
theorem coordinate_representation_of_quadratic_forms
    {F : Type*} [Field F] {n : ℕ} (_h_pos : 0 < n) (q : (Fin n → F) → F) :
    (∃ β : LinearMap.BilinForm F (Fin n → F), ∀ x : Fin n → F, q x = β x x) ↔
      (∃ A : Fin n → Fin n → F,
        ∀ x : Fin n → F, q x = ∑ k : Fin n, ∑ j : Fin n, A j k * x j * x k) := by
  constructor
  · -- Quadratic Form Implies Coordinate Representation
    rintro ⟨β, hq⟩
    refine ⟨fun j k => β (Pi.single j (1 : F)) (Pi.single k (1 : F)), fun x => ?_⟩
    have hx : x = ∑ j : Fin n, x j • (Pi.single j (1 : F) : Fin n → F) :=
      vec_eq_sum_single x
    calc
      q x = β x x := hq x
      _ = β (∑ j : Fin n, x j • (Pi.single j (1 : F) : Fin n → F))
            (∑ k : Fin n, x k • (Pi.single k (1 : F) : Fin n → F)) := by
            conv_lhs => rw [hx]
      _ = ∑ k : Fin n, x k * β (∑ j : Fin n, x j • (Pi.single j (1 : F) : Fin n → F))
            (Pi.single k (1 : F)) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_smul, smul_eq_mul]
      _ = ∑ k : Fin n, ∑ j : Fin n,
            β (Pi.single j (1 : F)) (Pi.single k (1 : F)) * x j * x k := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [map_sum, LinearMap.sum_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
            ring
  · -- Coordinate Representation Implies Quadratic Form
    rintro ⟨A, hA⟩
    refine ⟨bilinOfMatrix A, fun x => ?_⟩
    calc
      q x = ∑ k : Fin n, ∑ j : Fin n, A j k * x j * x k := hA x
      _ = bilinOfMatrix A x x := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises and conclusion of `coordinate_representation_of_quadratic_forms`
are jointly satisfiable over `ℝ` for `n = 2` via `q₀(x₀, x₁) = x₀² - 3 x₀ x₁ + 5 x₁²`
with matrix `A = ![![1, -3], ![0, 5]]`.
-/
lemma coordinate_representation_of_quadratic_forms_witness :
    ∃ (q : (Fin 2 → ℝ) → ℝ) (A : Fin 2 → Fin 2 → ℝ),
      (0 < (2 : ℕ)) ∧
      (∀ x : Fin 2 → ℝ, q x = ∑ k : Fin 2, ∑ j : Fin 2, A j k * x j * x k) ∧
      (∃ β : LinearMap.BilinForm ℝ (Fin 2 → ℝ), ∀ x : Fin 2 → ℝ, q x = β x x) ∧
      (∃ x₁ x₂ : Fin 2 → ℝ, q x₁ ≠ q x₂) := by
  let q₀ : (Fin 2 → ℝ) → ℝ := fun x => (x 0) ^ 2 - 3 * x 0 * x 1 + 5 * (x 1) ^ 2
  let A₀ : Fin 2 → Fin 2 → ℝ := fun j k =>
    match j, k with
    | 0, 0 => 1
    | 0, 1 => -3
    | 1, 0 => 0
    | 1, 1 => 5
  have hrep : ∀ x : Fin 2 → ℝ, q₀ x = ∑ k : Fin 2, ∑ j : Fin 2, A₀ j k * x j * x k := by
    intro x
    simp [q₀, A₀, Fin.sum_univ_two]
    ring
  refine ⟨q₀, A₀, by norm_num, hrep, ?_, ?_⟩
  · exact (coordinate_representation_of_quadratic_forms (by norm_num) q₀).mpr ⟨A₀, hrep⟩
  · refine ⟨fun _ => 0, Pi.single 0 (1 : ℝ), ?_⟩
    simp [q₀]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.coordinate_representation_of_quadratic_forms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinate_representation_of_quadratic_forms

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.coordinate_representation_of_quadratic_forms_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinate_representation_of_quadratic_forms_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1
