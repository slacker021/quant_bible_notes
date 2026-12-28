-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 — The Minimal Polynomial
# Target: Theorem: Identification of Eigenvalues with Zeros of the Minimal Polynomial
# Markdown Proof: [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thms. 5.27 & 5.31
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  In Part (a), the scalar field is generalized from `ℝ` and `ℂ` to an arbitrary `[Field 𝔽]`.
  In Part (b), the scalar field is `ℂ` with `Module.finrank ℂ V ≥ 1` (equivalently `Nontrivial V`).
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2

open Polynomial

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that if `v` is an eigenvector of `T` with eigenvalue `lam`, then applying `aeval T p`
to `v` scales `v` by `p.eval lam`.
-/
private lemma aeval_apply_eigenvector
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (lam : 𝔽)
    (v : V)
    (hv : T v = lam • v)
    (p : 𝔽[X]) :
    aeval T p v = (p.eval lam) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp [map_add, hp, hq, add_smul]
  | monomial n c =>
      have h_pow : ∀ k : ℕ, (T ^ k) v = (lam ^ k) • v := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            calc
              (T ^ (k + 1)) v = T ((T ^ k) v) := by
                rw [pow_succ']
                rfl
              _ = T ((lam ^ k) • v) := by rw [ih]
              _ = (lam ^ k) • T v := map_smul T (lam ^ k) v
              _ = (lam ^ k) • (lam • v) := by rw [hv]
              _ = (lam ^ (k + 1)) • v := by rw [smul_smul, pow_succ]
      simp [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, h_pow n, smul_smul]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Part (a): For a linear operator `T` on a finite-dimensional vector space `V` over a field `𝔽`,
the eigenvalues of `T` are precisely the zeros of the minimal polynomial `minpoly 𝔽 T` in `𝔽`.
-/
theorem eigenvalues_iff_minpoly_eval_eq_zero
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (lam : 𝔽) :
    (∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔ (minpoly 𝔽 T).eval lam = 0 := by
  -- Boundary case: dim V = 0 (V is a subsingleton).
  by_cases hV : Subsingleton V
  · have h_no_eig : ¬ ∃ v : V, v ≠ 0 ∧ T v = lam • v := by
      rintro ⟨v, hv_ne, _⟩
      exact hv_ne (Subsingleton.elim v 0)
    have h_aeval_one : aeval T (1 : 𝔽[X]) = 0 := by
      ext v
      exact Subsingleton.elim _ _
    have h_min_dvd_one : minpoly 𝔽 T ∣ (1 : 𝔽[X]) := minpoly.dvd 𝔽 T h_aeval_one
    have h_eval_ne : (minpoly 𝔽 T).eval lam ≠ 0 := by
      intro h_eval
      rcases h_min_dvd_one with ⟨q, hq⟩
      have h1 : (1 : 𝔽) = (minpoly 𝔽 T).eval lam * q.eval lam := by
        simpa [eval_one, eval_mul] using congrArg (eval lam) hq
      rw [h_eval, zero_mul] at h1
      exact one_ne_zero h1
    exact ⟨fun h => (h_no_eig h).elim, fun h => (h_eval_ne h).elim⟩
  -- Main case: dim V ≥ 1 (V is nontrivial).
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    have h_int : IsIntegral 𝔽 T := Algebra.IsIntegral.isIntegral T
    have h_monic : (minpoly 𝔽 T).Monic := minpoly.monic h_int
    constructor
    -- Forward direction: lam is an eigenvalue of T ⇒ (minpoly 𝔽 T).eval lam = 0.
    · rintro ⟨v, hv_ne, hv_eig⟩
      have h_zero : aeval T (minpoly 𝔽 T) v = 0 := by
        rw [minpoly.aeval 𝔽 T]
        rfl
      have h_scale : ((minpoly 𝔽 T).eval lam) • v = 0 := by
        rw [← aeval_apply_eigenvector T lam v hv_eig (minpoly 𝔽 T)]
        exact h_zero
      exact (smul_eq_zero.mp h_scale).resolve_right hv_ne
    -- Converse direction: (minpoly 𝔽 T).eval lam = 0 ⇒ lam is an eigenvalue of T.
    · intro h_root
      have h_dvd : (X - C lam) ∣ minpoly 𝔽 T := dvd_iff_isRoot.mpr h_root
      rcases h_dvd with ⟨q, hq⟩
      have h_ne_zero : minpoly 𝔽 T ≠ 0 := h_monic.ne_zero
      have h_q_ne : q ≠ 0 := by
        intro hq0
        rw [hq0, mul_zero] at hq
        exact h_ne_zero hq
      have h_q_monic : q.Monic := by
        have h_lc : (minpoly 𝔽 T).leadingCoeff = (X - C lam).leadingCoeff * q.leadingCoeff := by
          rw [hq, leadingCoeff_mul]
        rw [h_monic.leadingCoeff, (monic_X_sub_C lam).leadingCoeff, one_mul] at h_lc
        exact h_lc.symm
      have h_deg_lt : q.natDegree < (minpoly 𝔽 T).natDegree := by
        have h_deg : (minpoly 𝔽 T).natDegree = (X - C lam).natDegree + q.natDegree := by
          rw [hq, natDegree_mul (monic_X_sub_C lam).ne_zero h_q_ne]
        rw [natDegree_X_sub_C] at h_deg
        omega
      have h_q_aeval_ne : aeval T q ≠ 0 := by
        intro hq_zero
        have h_le : (minpoly 𝔽 T).degree ≤ q.degree := minpoly.min 𝔽 T h_q_monic hq_zero
        have h_nat_le : (minpoly 𝔽 T).natDegree ≤ q.natDegree :=
          natDegree_le_natDegree h_le
        omega
      have h_exists_v : ∃ v : V, aeval T q v ≠ 0 := by
        by_contra h_all
        push Not at h_all
        apply h_q_aeval_ne
        ext v
        exact h_all v
      rcases h_exists_v with ⟨v, hw_ne⟩
      refine ⟨aeval T q v, hw_ne, ?_⟩
      have h_apply : (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) (aeval T q v) = 0 := by
        have h_fac :
            aeval T (minpoly 𝔽 T) =
              (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) * aeval T q := by
          rw [hq, map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
          rfl
        have h_zero : aeval T (minpoly 𝔽 T) v = 0 := by
          rw [minpoly.aeval 𝔽 T]
          rfl
        rw [← h_zero, h_fac]
        rfl
      have h_sub : T (aeval T q v) - lam • (aeval T q v) = 0 := by
        simpa [LinearMap.sub_apply, LinearMap.smul_apply] using h_apply
      exact sub_eq_zero.mp h_sub

/--
Part (b): Over `ℂ` on a nonzero finite-dimensional vector space `V`, the minimal polynomial
of `T` splits into `m = deg(minpoly ℂ T) ≥ 1` linear factors `(X - C λ_k)`, and the scalars
`λ_1, ..., λ_m` are precisely the eigenvalues of `T` (possibly with repetitions).
-/
theorem minpoly_linear_factorization_complex
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (T : V →ₗ[ℂ] V) :
    1 ≤ (minpoly ℂ T).natDegree ∧
    ∃ rs : List ℂ,
      rs.length = (minpoly ℂ T).natDegree ∧
      minpoly ℂ T = (rs.map (fun r => X - C r)).prod ∧
      ∀ lam : ℂ, (∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔ lam ∈ rs := by
  have h_int : IsIntegral ℂ T := Algebra.IsIntegral.isIntegral T
  have h_monic : (minpoly ℂ T).Monic := minpoly.monic h_int
  have h_deg_pos : 1 ≤ (minpoly ℂ T).natDegree := minpoly.natDegree_pos h_int
  have h_splits : (minpoly ℂ T).Splits := IsAlgClosed.splits (minpoly ℂ T)
  let ms : Multiset ℂ := (minpoly ℂ T).roots
  have h_card : ms.card = (minpoly ℂ T).natDegree := h_splits.natDegree_eq_card_roots.symm
  have h_prod : minpoly ℂ T = (ms.map (fun r => X - C r)).prod := by
    have h_eq := h_splits.eq_prod_roots
    rw [h_monic.leadingCoeff, map_one, one_mul] at h_eq
    exact h_eq
  refine ⟨h_deg_pos, ms.toList, ?_, ?_, ?_⟩
  · simpa [Multiset.length_toList] using h_card
  · simpa [Multiset.map_coe, Multiset.prod_coe, Multiset.coe_toList] using h_prod
  · intro lam
    rw [eigenvalues_iff_minpoly_eval_eq_zero T lam]
    rw [Multiset.mem_toList]
    exact (Polynomial.mem_roots h_monic.ne_zero).symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of both parts are realized on `ℂ × ℂ` with
`T(z₁, z₂) = (2 * z₁ + z₂, 2 * z₂)`, which has eigenvalue `2` with eigenvector `(1, 0)`.
-/
lemma identification_of_eigenvalues_with_zeros_of_minpoly_witness :
    ∃ (T : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) (lam : ℂ) (v : ℂ × ℂ),
      v ≠ 0 ∧
      T v = lam • v ∧
      (minpoly ℂ T).eval lam = 0 ∧
      1 ≤ (minpoly ℂ T).natDegree := by
  let T : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun p => (2 * p.1 + p.2, 2 * p.2)
      map_add' := fun p q => by
        ext <;> dsimp <;> ring
      map_smul' := fun c p => by
        ext <;> dsimp <;> ring }
  let v : ℂ × ℂ := (1, 0)
  have hv_ne : v ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp [v] at h1
  have hv_eig : T v = (2 : ℂ) • v := by
    ext <;> simp [T, v]
  have h_eval : (minpoly ℂ T).eval (2 : ℂ) = 0 :=
    (eigenvalues_iff_minpoly_eval_eq_zero T 2).mp ⟨v, hv_ne, hv_eig⟩
  have h_pos : 1 ≤ (minpoly ℂ T).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral T)
  exact ⟨T, 2, v, hv_ne, hv_eig, h_eval, h_pos⟩

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2

-- Zone 7: Guarded Axiom Inspection (Strict Standard Kernel Only)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.eigenvalues_iff_minpoly_eval_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.eigenvalues_iff_minpoly_eval_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.minpoly_linear_factorization_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.minpoly_linear_factorization_complex
