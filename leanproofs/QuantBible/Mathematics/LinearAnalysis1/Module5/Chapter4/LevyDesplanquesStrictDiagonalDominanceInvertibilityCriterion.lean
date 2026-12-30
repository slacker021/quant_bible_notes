-- Zone 1: Targeted Imports
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.GershgorinDiskTheorem

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 5 - Eigenvalues and Eigenvectors
# Chapter: Chapter 4 - Diagonalizable Operators
# Target: Corollary: Levy–Desplanques Strict Diagonal Dominance Invertibility Criterion
# Markdown Proof: [[Proof of Levy-Desplanques Strict Diagonal Dominance Invertibility Criterion]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Exercise 5D.13
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ` and `ℂ` to an arbitrary `NormedField F`.
  Additional Lean-only technical typeclasses: `[NormedField F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4

open scoped BigOperators Matrix

-- Zone 5: Primary Target Theorems
/--
Establishes that a strictly row diagonally dominant square matrix over a normed field has
trivial null space (equivalently, `0` is not an eigenvalue, so the matrix is invertible).
-/
theorem levy_desplanques_row_injective
    {F : Type*} [NormedField F]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F)
    (h_dom : ∀ j : Fin n, ∑ k ∈ Finset.univ.erase j, ‖A j k‖ < ‖A j j‖) :
    Function.Injective A.mulVec := by
  intro u v huv
  by_contra h_ne
  have h_sub_ne : u - v ≠ 0 := sub_ne_zero.mpr h_ne
  have h_eigen : A.mulVec (u - v) = (0 : F) • (u - v) := by
    rw [Matrix.mulVec_sub, huv, sub_self, zero_smul]
  obtain ⟨j, hj⟩ := gershgorin_disk_row A 0 (u - v) h_sub_ne h_eigen
  simp only [zero_sub, norm_neg] at hj
  linarith [h_dom j]

/--
Establishes that a strictly column diagonally dominant square matrix over a normed field has
trivial null space for its transpose (equivalently, `0` is not an eigenvalue of `Aᵀ`).
-/
theorem levy_desplanques_col_injective
    {F : Type*} [NormedField F]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F)
    (h_dom : ∀ k : Fin n, ∑ j ∈ Finset.univ.erase k, ‖A j k‖ < ‖A k k‖) :
    Function.Injective Aᵀ.mulVec := by
  exact levy_desplanques_row_injective Aᵀ h_dom

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `levy_desplanques_row_injective` are jointly satisfiable on
`ℝ²` by a non-diagonal strictly diagonally dominant matrix.
-/
lemma levy_desplanques_row_witness :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ∀ j : Fin 2, ∑ k ∈ Finset.univ.erase j, ‖A j k‖ < ‖A j j‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 1], ![1, 3]]
  refine ⟨A, ?_⟩
  intro j
  fin_cases j <;> simp [A] <;> norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.levy_desplanques_row_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms levy_desplanques_row_injective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.levy_desplanques_col_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms levy_desplanques_col_injective

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.levy_desplanques_row_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms levy_desplanques_row_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4
