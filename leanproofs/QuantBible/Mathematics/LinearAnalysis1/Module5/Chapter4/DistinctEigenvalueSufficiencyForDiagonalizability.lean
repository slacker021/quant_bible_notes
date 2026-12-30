-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 5 - Eigenvalues and Eigenvectors
# Chapter: Chapter 4 - Diagonalizable Operators
# Target: Corollary: Distinct-Eigenvalue Sufficiency for Diagonalizability
# Markdown Proof: [[Proof of Distinct-Eigenvalue Sufficiency for Diagonalizability]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Corollary 5.45
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ` and `ℂ` to an arbitrary field `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4

open Module

-- Zone 5: Primary Target Theorem
/--
Establishes that a linear operator on a finite-dimensional vector space over a field that
admits `dim V` pairwise distinct eigenvalues possesses a basis of eigenvectors (and is
therefore diagonalizable).
-/
theorem distinct_eigenvalue_sufficiency_for_diagonalizability
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : End F V)
    (lam : Fin (finrank F V) → F)
    (v : Fin (finrank F V) → V)
    (h_distinct : Function.Injective lam)
    (h_nonzero : ∀ k, v k ≠ 0)
    (h_eigen : ∀ k, T (v k) = lam k • v k) :
    ∃ b : Basis (Fin (finrank F V)) F V,
      (∀ k, T (b k) = lam k • b k) ∧
      (∀ j k, j ≠ k → LinearMap.toMatrix b b T j k = 0) := by
  have h_indep_eig : iSupIndep (fun k => T.eigenspace (lam k)) :=
    (End.eigenspaces_iSupIndep T).comp h_distinct
  have h_li : LinearIndependent F v := by
    refine h_indep_eig.linearIndependent (fun k => T.eigenspace (lam k)) (fun k => ?_) h_nonzero
    rw [End.mem_eigenspace_iff]
    exact h_eigen k
  by_cases h_zero : finrank F V = 0
  · letI : Subsingleton V := finrank_zero_iff.mp h_zero
    let b : Basis (Fin (finrank F V)) F V := by
      rw [h_zero]
      exact Basis.empty V
    refine ⟨b, ?_, ?_⟩
    · intro k; exact (h_zero ▸ k).elim0
    · intro j; exact (h_zero ▸ j).elim0
  · have : Nonempty (Fin (finrank F V)) := ⟨⟨0, Nat.pos_of_ne_zero h_zero⟩⟩
    let b : Basis (Fin (finrank F V)) F V :=
      basisOfLinearIndependentOfCardEqFinrank h_li (by simp)
    refine ⟨b, ?_, ?_⟩
    · intro k
      have hb : b k = v k := by simp [b]
      rw [hb]
      exact h_eigen k
    · intro j k hjk
      have hb : b k = v k := by simp [b]
      rw [LinearMap.toMatrix_apply, hb, h_eigen k, map_smul]
      have hbk : b.repr (v k) = Finsupp.single k 1 := by
        rw [← hb, b.repr_self]
      simp [hbk, hjk.symm]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `distinct_eigenvalue_sufficiency_for_diagonalizability` are
jointly satisfiable on `ℝ²` by a non-scalar diagonal operator.
-/
lemma distinct_eigenvalue_sufficiency_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
      (lam : Fin 2 → ℝ)
      (v : Fin 2 → (Fin 2 → ℝ)),
      Function.Injective lam ∧
      (∀ k, v k ≠ 0) ∧
      (∀ k, T (v k) = lam k • v k) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    Matrix.toLin' (Matrix.diagonal ![2, 5])
  let lam : Fin 2 → ℝ := ![2, 5]
  let v : Fin 2 → (Fin 2 → ℝ) := fun k => Pi.single k 1
  refine ⟨T, lam, v, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  · intro k hk
    have h := congrFun hk k
    simp [v] at h
  · intro k
    ext j
    fin_cases k <;> fin_cases j <;>
      simp [T, lam, v, Matrix.toLin'_apply, Matrix.mulVec_diagonal]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.distinct_eigenvalue_sufficiency_for_diagonalizability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distinct_eigenvalue_sufficiency_for_diagonalizability

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.distinct_eigenvalue_sufficiency_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms distinct_eigenvalue_sufficiency_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4
