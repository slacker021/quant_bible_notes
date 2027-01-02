-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Theorem: Determinant of the Vandermonde Matrix
# Markdown Proof: [[Proof of Determinant of the Vandermonde Matrix]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ` to any commutative ring `[CommRing F]`.
  The hypothesis `n ≥ 2` is not required in Lean since the empty product equals `1`.
  `Matrix.vandermonde β` has `(j, k)` entry `β j ^ k.val` for `j, k : Fin n`, matching
  `A_{j,k} = β_j^{k-1}` under 0-based indexing.
  The product `∏ k : Fin n, ∏ j ∈ Finset.Iio k, (β k - β j)` matches
  `∏_{1 ≤ j < k ≤ n} (β_k - β_j)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 3: Main Theorem
/-- **Determinant of the Vandermonde Matrix.**
For any commutative ring `F`, natural number `n`, and scalars `β : Fin n → F`,
the determinant of the Vandermonde matrix `(β j ^ k.val)_{j,k}` equals
`∏ k : Fin n, ∏ j ∈ Finset.Iio k, (β k - β j)`. -/
theorem det_vandermonde_matrix
    {F : Type*} [CommRing F] {n : ℕ} (β : Fin n → F) :
    (Matrix.vandermonde β).det =
      ∏ k : Fin n, ∏ j ∈ Finset.Iio k, (β k - β j) := by
  rw [Matrix.det_vandermonde]
  rw [Finset.prod_comm']
  intro i j
  simp [Finset.mem_Ioi, Finset.mem_Iio]

-- Zone 4: Non-Vacuity Witness
/-- **Non-Vacuity Witness.**
Taking `n = 2`, `β 0 = 1`, and `β 1 = 3` in `ℝ` gives `det A = 3 - 1 = 2 ≠ 0`. -/
theorem det_vandermonde_matrix_witness :
    ∃ (β : Fin 2 → ℝ),
      β 0 = 1 ∧
      β 1 = 3 ∧
      (Matrix.vandermonde β).det = 2 ∧
      (Matrix.vandermonde β).det =
        ∏ k : Fin 2, ∏ j ∈ Finset.Iio k, (β k - β j) ∧
      (Matrix.vandermonde β).det ≠ 0 := by
  let β : Fin 2 → ℝ := ![1, 3]
  have hdet : (Matrix.vandermonde β).det = 2 := by
    rw [Matrix.det_fin_two]
    simp [Matrix.vandermonde, β]
    norm_num
  refine ⟨β, rfl, rfl, hdet, det_vandermonde_matrix β, ?_⟩
  rw [hdet]
  norm_num

-- Zone 5: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_vandermonde_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_vandermonde_matrix

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_vandermonde_matrix_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_vandermonde_matrix_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
