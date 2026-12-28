-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.LinearIndependenceOfEigenvectorsForDistinctEigenvalues

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 5 - Eigenvalues and Eigenvectors
# Chapter: Chapter 1 - Invariant Subspaces
# Target: Theorem: Rank-Tight Upper Bound on Distinct Eigenvalues
# Markdown Proof: [[Proof of Rank-Tight Upper Bound on Distinct Eigenvalues]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Exercise 5A.27 /
  Theorem 5.11 consequence (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ` and `ℂ` to an arbitrary field `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[Module.Finite F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that any finite family of eigenvectors corresponding to pairwise distinct nonzero
eigenvalues of `T` lies in `range T` and therefore has cardinality at most `finrank (range T)`.
-/
private lemma card_nonzero_eigenvalues_le_finrank_range
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : V →ₗ[F] V)
    (m : ℕ)
    (lam : Fin m → F)
    (v : Fin m → V)
    (h_distinct : Function.Injective lam)
    (h_nonzero_vec : ∀ k : Fin m, v k ≠ 0)
    (h_eigen : ∀ k : Fin m, T (v k) = lam k • v k)
    (h_nonzero_lam : ∀ k : Fin m, lam k ≠ 0) :
    m ≤ Module.finrank F (LinearMap.range T) := by
  by_cases hm : m = 0
  · subst hm
    exact Nat.zero_le _
  · have h_m_pos : 0 < m := Nat.pos_of_ne_zero hm
    have h_ind : LinearIndependent F v :=
      linear_independence_of_eigenvectors_for_distinct_eigenvalues
        T m h_m_pos lam v h_distinct h_nonzero_vec h_eigen
    have h_mem : ∀ k : Fin m, v k ∈ LinearMap.range T := by
      intro k
      refine ⟨(lam k)⁻¹ • v k, ?_⟩
      calc
        T ((lam k)⁻¹ • v k) = (lam k)⁻¹ • T (v k) := map_smul T (lam k)⁻¹ (v k)
        _ = (lam k)⁻¹ • (lam k • v k) := by rw [h_eigen k]
        _ = ((lam k)⁻¹ * lam k) • v k := (mul_smul (lam k)⁻¹ (lam k) (v k)).symm
        _ = (1 : F) • v k := by rw [inv_mul_cancel₀ (h_nonzero_lam k)]
        _ = v k := one_smul F (v k)
    let w : Fin m → LinearMap.range T := fun k => ⟨v k, h_mem k⟩
    have h_ind_w : LinearIndependent F w :=
      LinearIndependent.of_comp (LinearMap.range T).subtype h_ind
    simpa [Fintype.card_fin] using h_ind_w.fintype_card_le_finrank

-- Zone 5: Primary Target Theorem
/--
Establishes that any linear operator `T` on a finite-dimensional vector space over a field has
at most `1 + finrank (range T)` pairwise distinct eigenvalues.
-/
theorem rank_tight_upper_bound_on_distinct_eigenvalues
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (T : V →ₗ[F] V)
    (m : ℕ)
    (lam : Fin m → F)
    (v : Fin m → V)
    (h_distinct : Function.Injective lam)
    (h_nonzero : ∀ k : Fin m, v k ≠ 0)
    (h_eigen : ∀ k : Fin m, T (v k) = lam k • v k) :
    m ≤ 1 + Module.finrank F (LinearMap.range T) := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter fun k => lam k ≠ 0
  let t : Finset (Fin m) := Finset.univ.filter fun k => lam k = 0
  have h_part : s.card + t.card = m := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun k : Fin m => lam k ≠ 0)
    simpa [s, t, Finset.card_univ, Fintype.card_fin] using h
  have h_t_le_one : t.card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro i hi j hj
    have hi0 : lam i = 0 := (Finset.mem_filter.mp hi).2
    have hj0 : lam j = 0 := (Finset.mem_filter.mp hj).2
    exact h_distinct (hi0.trans hj0.symm)
  let e : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let lam' : Fin s.card → F := fun i => lam (e.symm i).val
  let v' : Fin s.card → V := fun i => v (e.symm i).val
  have h_distinct' : Function.Injective lam' := by
    intro i j h
    have hij : (e.symm i).val = (e.symm j).val := h_distinct h
    exact e.symm.injective (Subtype.ext hij)
  have h_nonzero' : ∀ i : Fin s.card, v' i ≠ 0 := fun i => h_nonzero (e.symm i).val
  have h_eigen' : ∀ i : Fin s.card, T (v' i) = lam' i • v' i := fun i => h_eigen (e.symm i).val
  have h_nonzero_lam' : ∀ i : Fin s.card, lam' i ≠ 0 := fun i =>
    (Finset.mem_filter.mp (e.symm i).property).2
  have h_s_le : s.card ≤ Module.finrank F (LinearMap.range T) :=
    card_nonzero_eigenvalues_le_finrank_range
      T s.card lam' v' h_distinct' h_nonzero' h_eigen' h_nonzero_lam'
  omega

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `rank_tight_upper_bound_on_distinct_eigenvalues` are jointly
satisfiable and the upper bound is tight on `ℝ³` with `T(x₀, x₁, x₂) = (x₀, 2x₁, 0)` and
distinct eigenvalues `0, 1, 2`.
-/
lemma rank_tight_upper_bound_on_distinct_eigenvalues_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) (lam : Fin 3 → ℝ) (v : Fin 3 → (Fin 3 → ℝ)),
      Function.Injective lam ∧
      (∀ k : Fin 3, v k ≠ 0) ∧
      (∀ k : Fin 3, T (v k) = lam k • v k) ∧
      3 = 1 + Module.finrank ℝ (LinearMap.range T) := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 0, 2 * x 1, 0]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp
        · simp [mul_add]
        · simp
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp
        · simp [mul_left_comm]
        · simp }
  let lam : Fin 3 → ℝ := ![1, 2, 0]
  let v : Fin 3 → (Fin 3 → ℝ) := ![fun i => if i = 0 then 1 else 0,
                                     fun i => if i = 1 then 1 else 0,
                                     fun i => if i = 2 then 1 else 0]
  have h_dist : Function.Injective lam := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [lam] at h ⊢
  have h_nz : ∀ k : Fin 3, v k ≠ 0 := by
    intro k h
    fin_cases k
    · have := congr_fun h 0
      simp [v] at this
    · have := congr_fun h 1
      simp [v] at this
    · have := congr_fun h 2
      simp [v] at this
  have h_eig : ∀ k : Fin 3, T (v k) = lam k • v k := by
    intro k
    fin_cases k <;> ext i <;> fin_cases i <;> simp [T, lam, v]
  have h_lower : 3 ≤ 1 + Module.finrank ℝ (LinearMap.range T) :=
    rank_tight_upper_bound_on_distinct_eigenvalues T 3 lam v h_dist h_nz h_eig
  have h_upper : Module.finrank ℝ (LinearMap.range T) ≤ 2 := by
    let p : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x => ![x 0, x 1]
        map_add' := fun x y => by
          ext i
          fin_cases i <;> simp
        map_smul' := fun c x => by
          ext i
          fin_cases i <;> simp }
    have h_ker_bot : LinearMap.ker (p.domRestrict (LinearMap.range T)) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      rintro ⟨y, x, rfl⟩ hy
      ext i
      fin_cases i
      · have := congr_fun hy 0
        simpa [p, T] using this
      · have := congr_fun hy 1
        simpa [p, T] using this
      · simp [T]
    have h_inj : Function.Injective (p.domRestrict (LinearMap.range T)) :=
      LinearMap.ker_eq_bot.mp h_ker_bot
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective h_inj
  exact ⟨T, lam, v, h_dist, h_nz, h_eig, by omega⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.rank_tight_upper_bound_on_distinct_eigenvalues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_tight_upper_bound_on_distinct_eigenvalues

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.rank_tight_upper_bound_on_distinct_eigenvalues_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_tight_upper_bound_on_distinct_eigenvalues_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
