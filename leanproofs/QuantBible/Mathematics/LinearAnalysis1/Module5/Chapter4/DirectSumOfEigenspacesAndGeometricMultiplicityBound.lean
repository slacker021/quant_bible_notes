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
# Target: Theorem: Direct Sum of Eigenspaces and Geometric Multiplicity Bound
# Markdown Proof: [[Proof of Direct Sum of Eigenspaces and Geometric Multiplicity Bound]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 5.42
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ` and `ℂ` to an arbitrary field `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  and `[FiniteDimensional F V]` for Parts 2 and 3.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4

open Module

-- Zone 5: Primary Target Theorems
/--
Establishes that eigenspaces corresponding to pairwise distinct eigenvalues of a linear operator
on an arbitrary vector space over a field are independent (their sum is direct).
-/
theorem direct_sum_of_eigenspaces
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : End F V)
    (m : ℕ)
    (lam : Fin m → F)
    (h_distinct : Function.Injective lam) :
    iSupIndep (fun k : Fin m => T.eigenspace (lam k)) := by
  have h_indep : iSupIndep (fun μ : F => T.eigenspace μ) :=
    End.eigenspaces_iSupIndep T
  exact h_indep.comp h_distinct

/--
Establishes the ambient dimension bound on the sum of geometric multiplicities of pairwise
distinct eigenvalues of a linear operator on a finite-dimensional vector space.
-/
theorem sum_finrank_eigenspace_le_finrank
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : End F V)
    (m : ℕ)
    (lam : Fin m → F)
    (h_distinct : Function.Injective lam) :
    ∑ k : Fin m, finrank F (T.eigenspace (lam k)) ≤ finrank F V := by
  have h_indep : iSupIndep (fun k : Fin m => T.eigenspace (lam k)) :=
    direct_sum_of_eigenspaces T m lam h_distinct
  have h_eq : finrank F (⨆ k : Fin m, T.eigenspace (lam k) : Submodule F V) =
      ∑ k : Fin m, finrank F (T.eigenspace (lam k)) := by
    have h_sup : ∀ (s : Finset (Fin m)),
        finrank F (⨆ k ∈ s, T.eigenspace (lam k) : Submodule F V) =
          ∑ k ∈ s, finrank F (T.eigenspace (lam k)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h_disj : Disjoint (T.eigenspace (lam a)) (⨆ k ∈ s, T.eigenspace (lam k)) := by
          refine (h_indep a).mono_right ?_
          refine iSup₂_le ?_
          intro k hk
          have hka : k ≠ a := fun h => ha (h ▸ hk)
          exact le_iSup₂_of_le k hka le_rfl
        have h_biSup : (⨆ k ∈ insert a s, T.eigenspace (lam k)) =
            T.eigenspace (lam a) ⊔ ⨆ k ∈ s, T.eigenspace (lam k) := by
          rw [Finset.iSup_insert]
        have h_mod := Submodule.finrank_sup_add_finrank_inf_eq
          (T.eigenspace (lam a)) (⨆ k ∈ s, T.eigenspace (lam k))
        rw [h_disj.eq_bot, finrank_bot, add_zero] at h_mod
        rw [h_biSup, h_mod, ih, Finset.sum_insert ha]
    have h_univ := h_sup Finset.univ
    simpa using h_univ
  calc
    ∑ k : Fin m, finrank F (T.eigenspace (lam k))
        = finrank F (⨆ k : Fin m, T.eigenspace (lam k) : Submodule F V) := h_eq.symm
    _ ≤ finrank F V := Submodule.finrank_le _

/--
Establishes that the sum of geometric multiplicities of pairwise distinct nonzero eigenvalues
is bounded above by the dimension of the range of the operator.
-/
theorem sum_finrank_eigenspace_le_finrank_range
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : End F V)
    (m : ℕ)
    (lam : Fin m → F)
    (h_distinct : Function.Injective lam)
    (h_nonzero : ∀ k : Fin m, lam k ≠ 0) :
    ∑ k : Fin m, finrank F (T.eigenspace (lam k)) ≤ finrank F (LinearMap.range T) := by
  have h_indep : iSupIndep (fun k : Fin m => T.eigenspace (lam k)) :=
    direct_sum_of_eigenspaces T m lam h_distinct
  have h_eq : finrank F (⨆ k : Fin m, T.eigenspace (lam k) : Submodule F V) =
      ∑ k : Fin m, finrank F (T.eigenspace (lam k)) := by
    have h_sup : ∀ (s : Finset (Fin m)),
        finrank F (⨆ k ∈ s, T.eigenspace (lam k) : Submodule F V) =
          ∑ k ∈ s, finrank F (T.eigenspace (lam k)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have h_disj : Disjoint (T.eigenspace (lam a)) (⨆ k ∈ s, T.eigenspace (lam k)) := by
          refine (h_indep a).mono_right ?_
          refine iSup₂_le ?_
          intro k hk
          have hka : k ≠ a := fun h => ha (h ▸ hk)
          exact le_iSup₂_of_le k hka le_rfl
        have h_biSup : (⨆ k ∈ insert a s, T.eigenspace (lam k)) =
            T.eigenspace (lam a) ⊔ ⨆ k ∈ s, T.eigenspace (lam k) := by
          rw [Finset.iSup_insert]
        have h_mod := Submodule.finrank_sup_add_finrank_inf_eq
          (T.eigenspace (lam a)) (⨆ k ∈ s, T.eigenspace (lam k))
        rw [h_disj.eq_bot, finrank_bot, add_zero] at h_mod
        rw [h_biSup, h_mod, ih, Finset.sum_insert ha]
    have h_univ := h_sup Finset.univ
    simpa using h_univ
  have h_le : (⨆ k : Fin m, T.eigenspace (lam k) : Submodule F V) ≤ LinearMap.range T := by
    refine iSup_le ?_
    intro k v hv
    rw [End.mem_eigenspace_iff] at hv
    refine ⟨(lam k)⁻¹ • v, ?_⟩
    calc
      T ((lam k)⁻¹ • v) = (lam k)⁻¹ • T v := map_smul T (lam k)⁻¹ v
      _ = (lam k)⁻¹ • (lam k • v) := by rw [hv]
      _ = ((lam k)⁻¹ * lam k) • v := by rw [smul_smul]
      _ = (1 : F) • v := by rw [inv_mul_cancel₀ (h_nonzero k)]
      _ = v := one_smul F v
  calc
    ∑ k : Fin m, finrank F (T.eigenspace (lam k))
        = finrank F (⨆ k : Fin m, T.eigenspace (lam k) : Submodule F V) := h_eq.symm
    _ ≤ finrank F (LinearMap.range T) := Submodule.finrank_mono h_le

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `sum_finrank_eigenspace_le_finrank_range` are jointly
satisfiable by a non-zero diagonal operator on `ℝ²` with two distinct nonzero eigenvalues.
-/
lemma direct_sum_of_eigenspaces_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (lam : Fin 2 → ℝ),
      Function.Injective lam ∧
      (∀ k : Fin 2, lam k ≠ 0) ∧
      T ≠ 0 := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    Matrix.toLin' (Matrix.diagonal ![2, 3])
  let lam : Fin 2 → ℝ := ![2, 3]
  refine ⟨T, lam, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢
  · intro k
    fin_cases k <;> norm_num [lam]
  · intro h_zero
    have h_eval := congrFun (LinearMap.congr_fun h_zero ![1, 0]) 0
    simp [T, Matrix.toLin'_apply, Matrix.mulVec_diagonal] at h_eval

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.direct_sum_of_eigenspaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_of_eigenspaces

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.sum_finrank_eigenspace_le_finrank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_finrank_eigenspace_le_finrank

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.sum_finrank_eigenspace_le_finrank_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_finrank_eigenspace_le_finrank_range

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4.direct_sum_of_eigenspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_of_eigenspaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter4
