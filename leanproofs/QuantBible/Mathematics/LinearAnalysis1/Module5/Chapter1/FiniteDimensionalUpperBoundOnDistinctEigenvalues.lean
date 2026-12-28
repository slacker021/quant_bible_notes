-- Zone 1: Targeted Imports
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.LinearIndependenceOfEigenvectorsForDistinctEigenvalues
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 5 - Eigenvalues and Eigenvectors
# Chapter: Chapter 1 - Invariant Subspaces
# Target: Theorem: Finite-Dimensional Upper Bound on Distinct Eigenvalues
# Markdown Proof: [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Corollary 5.11
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ` and `ℂ` to an arbitrary field `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[Module.Finite F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

-- Zone 5: Primary Target Theorem
/--
Establishes that on a finite-dimensional vector space `V` over a field `F`, any finite list of
pairwise distinct eigenvalues of a linear operator `T : V →ₗ[F] V` has length at most
`Module.finrank F V`.
-/
theorem finite_dimensional_upper_bound_on_distinct_eigenvalues
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : V →ₗ[F] V)
    (m : ℕ)
    (lam : Fin m → F)
    (h_distinct : Function.Injective lam)
    (h_eigenvalue : ∀ k : Fin m, ∃ v : V, v ≠ 0 ∧ T v = lam k • v) :
    m ≤ Module.finrank F V := by
  cases m with
  | zero =>
    -- Boundary case: `m = 0 ≤ finrank F V`.
    exact Nat.zero_le (Module.finrank F V)
  | succ k =>
    -- General case: extract a nonzero eigenvector for each distinct eigenvalue.
    choose v hv_nonzero hv_eigen using h_eigenvalue
    have h_ind : LinearIndependent F v :=
      linear_independence_of_eigenvectors_for_distinct_eigenvalues
        T (k + 1) (Nat.succ_pos k) lam v h_distinct hv_nonzero hv_eigen
    simpa [Fintype.card_fin] using LinearIndependent.fintype_card_le_finrank h_ind

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `finite_dimensional_upper_bound_on_distinct_eigenvalues` are
jointly satisfiable on `ℝ²` with `T(x₁, x₂) = (x₁, 2x₂)`, which has `dim ℝ² = 2` and `2`
distinct eigenvalues `1` and `2`.
-/
lemma finite_dimensional_upper_bound_on_distinct_eigenvalues_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (lam : Fin 2 → ℝ),
      Function.Injective lam ∧
      (∀ k : Fin 2, ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ T v = lam k • v) ∧
      Module.finrank ℝ (Fin 2 → ℝ) = 2 ∧
      lam 0 ≠ lam 1 := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0, 2 * x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp
        · simp [mul_add]
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp
        · simp [mul_left_comm] }
  let lam : Fin 2 → ℝ := ![1, 2]
  let v : Fin 2 → (Fin 2 → ℝ) := ![fun i => if i = 0 then 1 else 0,
                                     fun i => if i = 1 then 1 else 0]
  refine ⟨T, lam, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [lam] at h ⊢
  · intro k
    refine ⟨v k, ?_, ?_⟩
    · intro h
      fin_cases k
      · have := congr_fun h 0
        simp [v] at this
      · have := congr_fun h 1
        simp [v] at this
    · fin_cases k <;> ext i <;> fin_cases i <;> simp [T, lam, v]
  · simp [Module.finrank_fintype_fun_eq_card]
  · norm_num [lam]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.finite_dimensional_upper_bound_on_distinct_eigenvalues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_dimensional_upper_bound_on_distinct_eigenvalues

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.finite_dimensional_upper_bound_on_distinct_eigenvalues_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finite_dimensional_upper_bound_on_distinct_eigenvalues_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
