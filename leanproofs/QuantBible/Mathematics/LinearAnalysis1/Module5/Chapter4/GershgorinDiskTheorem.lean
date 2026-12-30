-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 5 - Eigenvalues and Eigenvectors
# Chapter: Chapter 4 - Diagonalizable Operators
# Target: Theorem: Gershgorin Disk Theorem (Row and Column Forms)
# Markdown Proof: [[Proof of Gershgorin Disk Theorem (Row and Column Forms)]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 5.65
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
Establishes the row form of the Gershgorin Disk Theorem: every eigenvalue of a square matrix
over a normed field lies in at least one closed row Gershgorin disk centered at a diagonal entry
with radius equal to the sum of the norms of the off-diagonal entries in that row.
-/
theorem gershgorin_disk_row
    {F : Type*} [NormedField F]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F)
    (lam : F)
    (w : Fin n → F)
    (h_nonzero : w ≠ 0)
    (h_eigen : A.mulVec w = lam • w) :
    ∃ j : Fin n,
      ‖lam - A j j‖ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ := by
  have h_exists_ne : ∃ i : Fin n, w i ≠ 0 := by
    by_contra h_all
    push Not at h_all
    exact h_nonzero (funext h_all)
  obtain ⟨i₀, hi₀⟩ := h_exists_ne
  have h_nonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun i => ‖w i‖) h_nonempty
  have h_wj_pos : 0 < ‖w j‖ := by
    have h_le : ‖w i₀‖ ≤ ‖w j‖ := hj_max i₀ (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (norm_pos_iff.mpr hi₀) h_le
  have h_row : ∑ k : Fin n, A j k * w k = lam * w j := by
    have h_eq := congrFun h_eigen j
    simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using h_eq
  have h_split :
      (lam - A j j) * w j = ∑ k ∈ Finset.univ.erase j, A j k * w k := by
    have h_add :
        A j j * w j + ∑ k ∈ Finset.univ.erase j, A j k * w k = lam * w j := by
      rw [← h_row]
      exact Finset.add_sum_erase Finset.univ (fun k => A j k * w k) (Finset.mem_univ j)
    calc
      (lam - A j j) * w j = lam * w j - A j j * w j := by ring
      _ = ∑ k ∈ Finset.univ.erase j, A j k * w k := (eq_sub_of_add_eq' h_add).symm
  have h_bound :
      ‖lam - A j j‖ * ‖w j‖ ≤ (∑ k ∈ Finset.univ.erase j, ‖A j k‖) * ‖w j‖ := by
    calc
      ‖lam - A j j‖ * ‖w j‖
          = ‖(lam - A j j) * w j‖ := (norm_mul _ _).symm
      _ = ‖∑ k ∈ Finset.univ.erase j, A j k * w k‖ := by rw [h_split]
      _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k * w k‖ := norm_sum_le _ _
      _ = ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖w k‖ := by
            simp_rw [norm_mul]
      _ ≤ ∑ k ∈ Finset.univ.erase j, ‖A j k‖ * ‖w j‖ := by
            refine Finset.sum_le_sum ?_
            intro k _
            exact mul_le_mul_of_nonneg_left (hj_max k (Finset.mem_univ k)) (norm_nonneg _)
      _ = (∑ k ∈ Finset.univ.erase j, ‖A j k‖) * ‖w j‖ := by
            rw [Finset.sum_mul]
  exact ⟨j, le_of_mul_le_mul_right h_bound h_wj_pos⟩

/--
Establishes the column form of the Gershgorin Disk Theorem by applying the row form to the
transpose matrix `Aᵀ`.
-/
theorem gershgorin_disk_col
    {F : Type*} [NormedField F]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F)
    (lam : F)
    (w : Fin n → F)
    (h_nonzero : w ≠ 0)
    (h_eigen : Aᵀ.mulVec w = lam • w) :
    ∃ k : Fin n,
      ‖lam - A k k‖ ≤ ∑ j ∈ Finset.univ.erase k, ‖A j k‖ := by
  exact gershgorin_disk_row Aᵀ lam w h_nonzero h_eigen

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `gershgorin_disk_row` are jointly satisfiable on `ℝ²` by a
non-diagonal matrix with a concrete nonzero eigenvector.
-/
lemma gershgorin_disk_row_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) (w : Fin 2 → ℝ),
      w ≠ 0 ∧ A.mulVec w = lam • w := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 1], ![1, 2]]
  let w : Fin 2 → ℝ := ![1, 1]
  refine ⟨A, 3, w, ?_, ?_⟩
  · intro h_zero
    have h := congrFun h_zero 0
    simp [w] at h
  · ext i
    fin_cases i <;>
      simp [A, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.gershgorin_disk_row' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gershgorin_disk_row

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.gershgorin_disk_col' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gershgorin_disk_col

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.gershgorin_disk_row_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gershgorin_disk_row_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4
