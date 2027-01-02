-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants and Multiplicativity
# Target: Proposition: Determinant of Upper-Triangular and Block Upper-Triangular Matrices
# Markdown Proof: [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar ring `F` generalizes `ℝ` and `ℂ` (both are commutative rings/fields).
  Upper-triangularity is expressed as `A.BlockTriangular id` (`∀ i j, j < i → A i j = 0`),
  two-block upper-triangularity via `Matrix.fromBlocks P Q 0 R`, and `m`-block
  upper-triangularity via `A.BlockTriangular Sigma.fst` on `Σ k : Fin m, Fin (sz k)`.
  Additional Lean-only technical typeclasses: `[CommRing F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 5: Primary Target Theorems
/--
The determinant of an upper-triangular `n × n` matrix over a commutative ring `F`
equals the product of its diagonal entries.
-/
theorem det_of_upper_triangular
    {F : Type*} [CommRing F]
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) F)
    (hA : A.BlockTriangular id) :
    A.det = ∏ k : Fin n, A k k :=
  Matrix.det_of_isUpperTriangular hA

/--
Two-block upper-triangular lemma: for `P ∈ F^{p×p}`, `Q ∈ F^{p×q}`, and `R ∈ F^{q×q}`,
`det [[P, Q], [0, R]] = (det P) * (det R)`.
-/
theorem det_two_block_upper_triangular
    {F : Type*} [CommRing F]
    {p q : ℕ}
    (P : Matrix (Fin p) (Fin p) F)
    (Q : Matrix (Fin p) (Fin q) F)
    (R : Matrix (Fin q) (Fin q) F) :
    (Matrix.fromBlocks P Q 0 R).det = P.det * R.det :=
  Matrix.det_fromBlocks_zero₂₁ P Q R

/--
For an `m`-block upper-triangular matrix with square diagonal blocks indexed by
`k : Fin m` of sizes `sz k`, its determinant equals the product of the determinants
of its diagonal blocks.
-/
theorem det_block_upper_triangular
    {F : Type*} [CommRing F]
    {m : ℕ}
    (sz : Fin m → ℕ)
    (hsz : ∀ k : Fin m, 0 < sz k)
    (A : Matrix (Σ k : Fin m, Fin (sz k)) (Σ k : Fin m, Fin (sz k)) F)
    (hA : A.BlockTriangular Sigma.fst) :
    A.det = ∏ k : Fin m, (A.toSquareBlock Sigma.fst k).det := by
  rw [hA.det]
  have h_img : Finset.image Sigma.fst (Finset.univ : Finset (Σ k : Fin m, Fin (sz k))) =
      Finset.univ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨⟨k, ⟨0, hsz k⟩⟩, rfl⟩
  rw [h_img]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-vacuity witness with `n = 3` and
`A = [[2, 1, 0], [0, 3, 4], [0, 0, 5]]` over `ℝ`, along with its block decomposition
`A₁ = [[2]]` and `A₂ = [[3, 4], [0, 5]]`:
`det A = 2 * 3 * 5 = 30 = (det A₁) * (det A₂) ≠ 0`.
-/
lemma determinant_of_upper_triangular_witness :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ)
      (A₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (A₂ : Matrix (Fin 2) (Fin 2) ℝ),
      A.BlockTriangular id ∧
      A.det = 30 ∧
      A.det = ∏ k : Fin 3, A k k ∧
      A₁.det * A₂.det = 30 ∧
      A.det ≠ 0 := by
  let A : Matrix (Fin 3) (Fin 3) ℝ :=
    !![2, 1, 0;
       0, 3, 4;
       0, 0, 5]
  let A₁ : Matrix (Fin 1) (Fin 1) ℝ := !![2]
  let A₂ : Matrix (Fin 2) (Fin 2) ℝ := !![3, 4; 0, 5]
  have hA : A.BlockTriangular id := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have h_prod : A.det = ∏ k : Fin 3, A k k :=
    det_of_upper_triangular A hA
  have h_det : A.det = 30 := by
    rw [h_prod, Fin.prod_univ_three]
    norm_num [A]
  have h_blocks : A₁.det * A₂.det = 30 := by
    simp [A₁, A₂, Matrix.det_fin_two]
    norm_num
  refine ⟨A, A₁, A₂, hA, h_det, h_prod, h_blocks, ?_⟩
  rw [h_det]
  norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_of_upper_triangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_of_upper_triangular

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_two_block_upper_triangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_two_block_upper_triangular

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.det_block_upper_triangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_block_upper_triangular

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.determinant_of_upper_triangular_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms determinant_of_upper_triangular_witness

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
