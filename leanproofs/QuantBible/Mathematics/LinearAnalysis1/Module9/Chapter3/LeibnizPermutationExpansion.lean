-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fin.VecNotation

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3
# Target: Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant
# Markdown Proof: [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed.
# Signature Fidelity Note:
  - The scalar field `F ∈ {ℝ, ℂ}` is generalized to any `[CommRing F]`.
  - Permutations of `(1, …, n)` are represented by `Equiv.Perm (Fin n)`, and
    `sign(σ)` by `Equiv.Perm.sign σ : ℤˣ`.
  - We prove the Leibniz permutation expansion formula
    `A.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin n, A (σ k) k`
    and its cast-to-`F` form
    `A.det = ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : F) * ∏ k : Fin n, A (σ k) k`.
  - We also record the evaluation of the identity matrix determinant `det (1) = 1`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

open scoped Matrix BigOperators

variable {F : Type*} [CommRing F] {n : ℕ}

section LeibnizPermutationExpansion

/--
Evaluating the determinant on the `n × n` identity matrix yields `1`.
-/
theorem det_identity_eq_one :
    Matrix.det (1 : Matrix (Fin n) (Fin n) F) = 1 :=
  Matrix.det_one

/--
Leibniz permutation expansion formula for the matrix determinant:
`det A = ∑ σ ∈ Perm(Fin n), sign(σ) • ∏ k, A (σ k) k`.
-/
theorem det_leibniz_expansion (A : Matrix (Fin n) (Fin n) F) :
    A.det = ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ k : Fin n, A (σ k) k := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp [Units.smul_def, zsmul_eq_mul]

/--
Leibniz permutation expansion formula with `sign(σ)` cast directly into `F`:
`det A = ∑ σ ∈ Perm(Fin n), (sign(σ) : F) * ∏ k, A (σ k) k`.
-/
theorem det_leibniz_expansion_mul (A : Matrix (Fin n) (Fin n) F) :
    A.det = ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : F) * ∏ k : Fin n, A (σ k) k :=
  Matrix.det_apply' A

end LeibnizPermutationExpansion

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-vacuity witness at `n = 2` over `ℚ`:
`A = ![![2, 1], ![3, 4]]` has `det A = 5 ≠ 0` and agrees with the Leibniz sum.
-/
lemma det_leibniz_non_vacuity_witness :
    let A : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of ![![2, 1], ![3, 4]]
    A.det = 5 ∧
      (∑ σ : Equiv.Perm (Fin 2), ((Equiv.Perm.sign σ : ℤ) : ℚ) * ∏ k : Fin 2, A (σ k) k) = 5 ∧
      A.det ≠ 0 := by
  intro A
  have hdet : A.det = 5 := by
    rw [Matrix.det_fin_two]
    norm_num [A]
  refine ⟨hdet, ?_, ?_⟩
  · rw [← det_leibniz_expansion_mul A, hdet]
  · rw [hdet]
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_identity_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_identity_eq_one

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_leibniz_expansion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_leibniz_expansion

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_leibniz_expansion_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_leibniz_expansion_mul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_leibniz_non_vacuity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_leibniz_non_vacuity_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
