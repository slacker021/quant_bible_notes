-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 2
# Target: Theorem: Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity
# Markdown Proof: [[Proof of Diagonal Entry Count in Upper-Triangular Matrices Equals
  Algebraic Multiplicity]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Theorem 8.23 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The theorem holds for every `n : ℕ` (including the boundary case `n = 0`), with the
  upper-triangular hypothesis stated as `∀ i j : Fin n, j < i → A i j = 0`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℂ V]`,
  and `[FiniteDimensional ℂ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Computes the characteristic polynomial of an upper-triangular complex matrix as
the product of linear factors corresponding to its main diagonal entries.
-/
private lemma charpoly_of_upper_triangular
    {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (h_upper : ∀ i j : Fin n, j < i → A i j = 0) :
    A.charpoly = ∏ i : Fin n, (Polynomial.X - Polynomial.C (A i i)) := by
  have h_bt : A.BlockTriangular id := by
    intro i j hij
    exact h_upper i j hij
  have h_char_bt : (A.charmatrix).BlockTriangular id := by
    intro i j hij
    have h_ne : i ≠ j := ne_of_gt hij
    simp [Matrix.charmatrix, h_bt hij, Matrix.diagonal, h_ne]
  calc
    A.charpoly = A.charmatrix.det := rfl
    _ = ∏ i : Fin n, A.charmatrix i i := Matrix.det_of_isUpperTriangular h_char_bt
    _ = ∏ i : Fin n, (Polynomial.X - Polynomial.C (A i i)) := by
      refine Finset.prod_congr rfl ?_
      intro i _
      simp [Matrix.charmatrix]

/--
Computes the root multiplicity of a scalar `μ` in a product of linear factors
`∏ i : Fin n, (X - C (d i))` as the count of indices `i` with `d i = μ`.
-/
private lemma rootMultiplicity_prod_X_sub_C_finset
    {α : Type*}
    (s : Finset α)
    (d : α → ℂ)
    (μ : ℂ) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (d i))).rootMultiplicity μ =
      (s.filter (fun i => d i = μ)).card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Polynomial.rootMultiplicity_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h_prod_ne : (∏ i ∈ s, (Polynomial.X - Polynomial.C (d i)) : Polynomial ℂ) ≠ 0 := by
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero (d i))
    have h_mul_ne : (Polynomial.X - Polynomial.C (d a)) *
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (d i))) ≠ 0 :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero (d a)) h_prod_ne
    rw [Polynomial.rootMultiplicity_mul h_mul_ne, ih]
    by_cases h : d a = μ
    · subst h
      simp [Polynomial.rootMultiplicity_X_sub_C, Finset.filter_insert, ha]
      omega
    · have h_zero : (Polynomial.X - Polynomial.C (d a)).rootMultiplicity μ = 0 := by
        apply Polynomial.rootMultiplicity_eq_zero
        simp [Polynomial.IsRoot.def, sub_eq_zero, Ne.symm h]
      simp [h_zero, Finset.filter_insert, h]

/--
Computes the root multiplicity of a scalar `μ` in a product of linear factors
`∏ i : Fin n, (X - C (d i))` as the count of indices `i` with `d i = μ`.
-/
private lemma rootMultiplicity_prod_X_sub_C
    {n : ℕ}
    (d : Fin n → ℂ)
    (μ : ℂ) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (d i))).rootMultiplicity μ =
      (Finset.univ.filter (fun i : Fin n => d i = μ)).card :=
  rootMultiplicity_prod_X_sub_C_finset Finset.univ d μ

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Shows that for a linear operator `T` on a finite-dimensional complex vector space `V`
whose matrix `A` with respect to a basis `b` is upper triangular, the algebraic
multiplicity `finrank ℂ (T.maxGenEigenspace μ)` equals the number of times `μ`
appears on the main diagonal of `A`.
-/
theorem diagonal_entry_count_equals_alg_mult
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ}
    (T : Module.End ℂ V)
    (b : Module.Basis (Fin n) ℂ V)
    (h_upper : ∀ i j : Fin n, j < i → LinearMap.toMatrix b b T i j = 0)
    (μ : ℂ) :
    Module.finrank ℂ (T.maxGenEigenspace μ) =
      (Finset.univ.filter (fun k : Fin n => LinearMap.toMatrix b b T k k = μ)).card := by
  -- Milestone 1: Identify `T.charpoly` with the characteristic polynomial of its matrix.
  have h_char_eq : T.charpoly = (LinearMap.toMatrix b b T).charpoly := by
    exact (LinearMap.charpoly_toMatrix T b).symm
  -- Milestone 2: Factor the characteristic polynomial along the upper-triangular diagonal.
  have h_factor : T.charpoly =
      ∏ k : Fin n, (Polynomial.X - Polynomial.C (LinearMap.toMatrix b b T k k)) := by
    calc
      T.charpoly = (LinearMap.toMatrix b b T).charpoly := h_char_eq
      _ = ∏ k : Fin n, (Polynomial.X - Polynomial.C (LinearMap.toMatrix b b T k k)) :=
        charpoly_of_upper_triangular (LinearMap.toMatrix b b T) h_upper
  -- Milestone 3: Relate algebraic multiplicity to root multiplicity in charpoly.
  have h_alg_mult : Module.finrank ℂ (T.maxGenEigenspace μ) =
      T.charpoly.rootMultiplicity μ := by
    exact LinearMap.finrank_maxGenEigenspace_eq T μ
  -- Milestone 4: Conclude by counting the matching diagonal factors.
  calc
    Module.finrank ℂ (T.maxGenEigenspace μ)
        = T.charpoly.rootMultiplicity μ := h_alg_mult
    _ = (∏ k : Fin n,
          (Polynomial.X - Polynomial.C (LinearMap.toMatrix b b T k k))).rootMultiplicity μ := by
        rw [h_factor]
    _ = (Finset.univ.filter (fun k : Fin n => LinearMap.toMatrix b b T k k = μ)).card :=
        rootMultiplicity_prod_X_sub_C (fun k => LinearMap.toMatrix b b T k k) μ

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `diagonal_entry_count_equals_alg_mult` are jointly
satisfiable by the non-diagonalizable Jordan block `[[1, 1], [0, 1]]` on `ℂ²`, where
the eigenvalue `1` has diagonal count and algebraic multiplicity `2`.
-/
lemma diagonal_entry_count_equals_alg_mult_witness :
    ∃ (T : Module.End ℂ (Fin 2 → ℂ))
      (b : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ)),
      (∀ i j : Fin 2, j < i → LinearMap.toMatrix b b T i j = 0) ∧
      LinearMap.toMatrix b b T 0 1 ≠ 0 ∧
      Module.finrank ℂ (T.maxGenEigenspace 1) = 2 := by
  let b : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) := Pi.basisFun ℂ (Fin 2)
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 1], ![0, 1]]
  let T : Module.End ℂ (Fin 2 → ℂ) := Matrix.toLin b b A
  have h_mat : LinearMap.toMatrix b b T = A := by
    exact LinearMap.toMatrix_toLin b b A
  have h_upper : ∀ i j : Fin 2, j < i → LinearMap.toMatrix b b T i j = 0 := by
    intro i j hij
    rw [h_mat]
    fin_cases i <;> fin_cases j <;> simp_all [A]
  have h_nondiag : LinearMap.toMatrix b b T 0 1 ≠ 0 := by
    rw [h_mat]
    simp [A]
  have h_mult : Module.finrank ℂ (T.maxGenEigenspace 1) = 2 := by
    rw [diagonal_entry_count_equals_alg_mult T b h_upper 1, h_mat]
    have h_all : Finset.univ.filter (fun k : Fin 2 => A k k = (1 : ℂ)) = Finset.univ := by
      refine Finset.filter_true_of_mem ?_
      intro k _
      fin_cases k <;> simp [A]
    rw [h_all, Finset.card_fin]
  exact ⟨T, b, h_upper, h_nondiag, h_mult⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.diagonal_entry_count_equals_alg_mult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonal_entry_count_equals_alg_mult

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2.diagonal_entry_count_equals_alg_mult_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagonal_entry_count_equals_alg_mult_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter2
