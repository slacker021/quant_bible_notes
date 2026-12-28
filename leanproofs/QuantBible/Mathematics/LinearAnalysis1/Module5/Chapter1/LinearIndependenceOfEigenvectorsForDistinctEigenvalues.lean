-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 5 - Eigenvalues and Eigenvectors
# Chapter: Chapter 1 - Invariant Subspaces
# Target: Theorem: Linear Independence of Eigenvectors for Distinct Eigenvalues
# Markdown Proof: [[Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 5.10
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `ℝ` and `ℂ` to an arbitrary field `F`.
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a scalar multiple of a nonzero vector over a field vanishes only when the scalar is zero.
-/
private lemma scalar_eq_zero_of_smul_eq_zero
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {c : F} {x : V} (hx : x ≠ 0) (h : c • x = 0) : c = 0 := by
  by_contra hc
  apply hx
  calc
    x = (1 : F) • x := (one_smul F x).symm
    _ = (c⁻¹ * c) • x := by rw [inv_mul_cancel₀ hc]
    _ = c⁻¹ • (c • x) := mul_smul c⁻¹ c x
    _ = c⁻¹ • (0 : V) := by rw [h]
    _ = 0 := smul_zero c⁻¹

-- Zone 5: Primary Target Theorem
/--
Establishes that eigenvectors corresponding to pairwise distinct eigenvalues of a linear operator
on an arbitrary vector space over a field are linearly independent.
-/
theorem linear_independence_of_eigenvectors_for_distinct_eigenvalues
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (T : V →ₗ[F] V)
    (m : ℕ)
    (h_m_pos : 0 < m)
    (lam : Fin m → F)
    (v : Fin m → V)
    (h_distinct : Function.Injective lam)
    (h_nonzero : ∀ k : Fin m, v k ≠ 0)
    (h_eigen : ∀ k : Fin m, T (v k) = lam k • v k) :
    LinearIndependent F v := by
  -- Prove by induction on `m` (mirroring the minimal counterexample reduction).
  induction m with
  | zero =>
    exact absurd h_m_pos (Nat.not_lt_zero 0)
  | succ n ih =>
    rw [Fintype.linearIndependent_iff]
    intro a h_sum
    cases n with
    | zero =>
      -- Base case: `m = 1`.
      intro k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      have h_single : a 0 • v 0 = 0 := by
        simpa [Fin.sum_univ_one] using h_sum
      exact scalar_eq_zero_of_smul_eq_zero (h_nonzero 0) h_single
    | succ d =>
      -- Inductive step: `m = d + 2 ≥ 2`.
      set last : Fin (d + 2) := Fin.last (d + 1)
      -- Milestone 1: Apply `T - lam last • id` to the linear relation.
      let S : V →ₗ[F] V := T - lam last • LinearMap.id
      have h_S_eigen : ∀ k : Fin (d + 2), S (v k) = (lam k - lam last) • v k := by
        intro k
        calc
          S (v k) = T (v k) - lam last • v k := rfl
          _ = lam k • v k - lam last • v k := by rw [h_eigen k]
          _ = (lam k - lam last) • v k := (sub_smul (lam k) (lam last) (v k)).symm
      have h_apply_S : ∑ k : Fin (d + 2), (a k * (lam k - lam last)) • v k = 0 := by
        calc
          ∑ k : Fin (d + 2), (a k * (lam k - lam last)) • v k
              = ∑ k : Fin (d + 2), a k • ((lam k - lam last) • v k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [mul_smul]
          _ = ∑ k : Fin (d + 2), a k • S (v k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [h_S_eigen k]
          _ = S (∑ k : Fin (d + 2), a k • v k) := by
                rw [map_sum]
                refine Finset.sum_congr rfl fun k _ => (map_smul S (a k) (v k)).symm
          _ = S 0 := by rw [h_sum]
          _ = 0 := map_zero S
      -- Milestone 2: Drop the vanishing last term to obtain a shorter relation.
      have h_short :
          ∑ i : Fin (d + 1), (a i.castSucc * (lam i.castSucc - lam last)) • v i.castSucc = 0 := by
        rw [Fin.sum_univ_castSucc] at h_apply_S
        have h_last_zero : (a last * (lam last - lam last)) • v last = 0 := by
          simp
        simpa [last, h_last_zero] using h_apply_S
      -- Milestone 3: Apply the inductive hypothesis to the first `d + 1` eigenvectors.
      have h_ind : LinearIndependent F (fun i : Fin (d + 1) => v i.castSucc) :=
        ih (Nat.succ_pos d)
          (fun i => lam i.castSucc)
          (fun i => v i.castSucc)
          (h_distinct.comp (Fin.castSucc_injective (d + 1)))
          (fun i => h_nonzero i.castSucc)
          (fun i => h_eigen i.castSucc)
      have h_coeff_prod :
          ∀ i : Fin (d + 1), a i.castSucc * (lam i.castSucc - lam last) = 0 :=
        Fintype.linearIndependent_iff.mp h_ind
          (fun i => a i.castSucc * (lam i.castSucc - lam last)) h_short
      have h_init_zero : ∀ i : Fin (d + 1), a i.castSucc = 0 := by
        intro i
        have h_ne : lam i.castSucc - lam last ≠ 0 := by
          intro h_eq
          have h_lam_eq : lam i.castSucc = lam last := sub_eq_zero.mp h_eq
          have h_idx_eq : i.castSucc = last := h_distinct h_lam_eq
          exact (Fin.castSucc_lt_last i).ne h_idx_eq
        exact (mul_eq_zero.mp (h_coeff_prod i)).resolve_right h_ne
      -- Milestone 4: Deduce that the last coefficient also vanishes.
      have h_last_coeff_zero : a last = 0 := by
        rw [Fin.sum_univ_castSucc] at h_sum
        have h_sum_init : ∑ i : Fin (d + 1), a i.castSucc • v i.castSucc = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [h_init_zero i, zero_smul]
        rw [h_sum_init, zero_add] at h_sum
        exact scalar_eq_zero_of_smul_eq_zero (h_nonzero last) h_sum
      intro k
      exact Fin.lastCases h_last_coeff_zero h_init_zero k

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `linear_independence_of_eigenvectors_for_distinct_eigenvalues` are
jointly satisfiable on `ℝ²` with `T(x₁, x₂) = (x₁, 2x₂)`, eigenvalues `1` and `2`, and the
standard basis vectors as eigenvectors.
-/
lemma linear_independence_of_eigenvectors_for_distinct_eigenvalues_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (lam : Fin 2 → ℝ) (v : Fin 2 → (Fin 2 → ℝ)),
      (0 < (2 : ℕ)) ∧
      Function.Injective lam ∧
      (∀ k : Fin 2, v k ≠ 0) ∧
      (∀ k : Fin 2, T (v k) = lam k • v k) ∧
      v 0 ≠ v 1 := by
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
  refine ⟨T, lam, v, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [lam] at h ⊢
  · intro k h
    fin_cases k
    · have := congr_fun h 0
      simp [v] at this
    · have := congr_fun h 1
      simp [v] at this
  · intro k
    fin_cases k <;> ext i <;> fin_cases i <;> simp [T, lam, v]
  · intro h
    have := congr_fun h 0
    simp [v] at this

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.linear_independence_of_eigenvectors_for_distinct_eigenvalues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_independence_of_eigenvectors_for_distinct_eigenvalues

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.linear_independence_of_eigenvectors_for_distinct_eigenvalues_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_independence_of_eigenvectors_for_distinct_eigenvalues_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
