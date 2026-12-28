-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Charpoly.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.IdentificationOfEigenvaluesWithZerosOfTheMinimalPolynomial

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 — The Minimal Polynomial
# Target: Theorem: Invertibility and Polynomial Inverse Formula via the Minimal Polynomial
# Markdown Proof:
  [[Proof of Invertibility and Polynomial Inverse Formula via the Minimal Polynomial]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Sec. 5.B
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from `ℝ` and `ℂ` to an arbitrary `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`, and `[Nontrivial V]` in Part 2 (mirroring `dim V ≥ 1`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2

open Polynomial Finset

-- Zone 4: Private Algebraic Helper Lemmas
private lemma coeff_finset_sum'
    {𝔽 ι : Type*} [Field 𝔽] (s : Finset ι) (f : ι → 𝔽[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private lemma inv_pow_mul_pow
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {T S : V →ₗ[𝔽] V}
    (hST : S * T = 1)
    {j m : ℕ} (hjm : j ≤ m) :
    S ^ j * T ^ m = T ^ (m - j) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hjm' : j ≤ m := Nat.le_of_succ_le hjm
      have hsub : m - j = 1 + (m - (j + 1)) := by omega
      calc
        S ^ (j + 1) * T ^ m = S * (S ^ j * T ^ m) := by
          rw [pow_succ', mul_assoc]
        _ = S * T ^ (m - j) := by rw [ih hjm']
        _ = S * (T * T ^ (m - (j + 1))) := by
          rw [hsub, pow_add, pow_one]
        _ = (S * T) * T ^ (m - (j + 1)) := by rw [mul_assoc]
        _ = T ^ (m - (j + 1)) := by rw [hST, one_mul]

private lemma inv_pow_cancel_right
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {T S : V →ₗ[𝔽] V}
    (hTS : T * S = 1)
    (m : ℕ) :
    T ^ m * S ^ m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      calc
        T ^ (m + 1) * S ^ (m + 1) = T ^ m * (T * S) * S ^ m := by
          rw [pow_succ, pow_succ']
          simp [mul_assoc]
        _ = T ^ m * S ^ m := by rw [hTS, mul_one]
        _ = 1 := ih

private lemma bijective_of_left_right_inv
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {T S : V →ₗ[𝔽] V}
    (hTS : T * S = 1)
    (hST : S * T = 1) :
    Function.Bijective T := by
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have h := congrArg S hxy
    have hx : S (T x) = x := by
      change (S * T) x = x
      rw [hST]
      rfl
    have hy : S (T y) = y := by
      change (S * T) y = y
      rw [hST]
      rfl
    rw [hx, hy] at h
    exact h
  · intro y
    refine ⟨S y, ?_⟩
    change (T * S) y = y
    rw [hTS]
    rfl

-- Zone 5: Primary Target Theorems
/--
Part 1: For a linear operator `T` on a finite-dimensional vector space `V` over a field `𝔽`,
`T` is not invertible if and only if the constant term `(minpoly 𝔽 T).eval 0` of its minimal
polynomial is zero.
-/
theorem not_invertible_iff_minpoly_eval_zero
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    ¬ Function.Bijective T ↔ (minpoly 𝔽 T).eval 0 = 0 := by
  rw [← eigenvalues_iff_minpoly_eval_eq_zero T 0]
  constructor
  · intro h_not_bij
    have h_not_inj : ¬ Function.Injective T := fun h_inj =>
      h_not_bij ⟨h_inj, LinearMap.injective_iff_surjective.mp h_inj⟩
    rw [injective_iff_map_eq_zero] at h_not_inj
    push Not at h_not_inj
    rcases h_not_inj with ⟨v, hv_zero, hv_ne⟩
    exact ⟨v, hv_ne, by simpa using hv_zero⟩
  · rintro ⟨v, hv_ne, hv_eig⟩ h_bij
    have h_zero : T v = 0 := by simpa using hv_eig
    have h_v0 : v = 0 := h_bij.1 (by simpa using h_zero)
    exact hv_ne h_v0

/--
Part 2 (Inverse Formula): If `T` is an invertible linear operator on a nonzero
finite-dimensional vector space `V` over `𝔽`, then `m = deg(minpoly 𝔽 T) ≥ 1`,
`c₀ = (minpoly 𝔽 T).eval 0 ≠ 0`, and the operator
`S = -c₀⁻¹ • ∑_{k=1}^m c_k T^{k-1}` is the two-sided inverse of `T`.
-/
theorem inv_eq_polynomial_formula_of_minpoly
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V] [Nontrivial V]
    (T : V →ₗ[𝔽] V)
    (hT : Function.Bijective T) :
    let m := (minpoly 𝔽 T).natDegree
    let c₀ := (minpoly 𝔽 T).eval 0
    let S : V →ₗ[𝔽] V :=
      (-c₀⁻¹) • ∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ (k - 1)
    1 ≤ m ∧ c₀ ≠ 0 ∧ T * S = 1 ∧ S * T = 1 := by
  intro m c₀ S
  have h_int : IsIntegral 𝔽 T := Algebra.IsIntegral.isIntegral T
  have hm_pos : 1 ≤ m := minpoly.natDegree_pos h_int
  have hc0_ne : c₀ ≠ 0 := by
    intro h0
    exact (not_invertible_iff_minpoly_eval_zero T).mpr h0 hT
  have h_sum_split :
      aeval T (minpoly 𝔽 T) =
        c₀ • (1 : V →ₗ[𝔽] V) +
          ∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ k := by
    rw [aeval_eq_sum_range, Finset.sum_range_succ']
    have h_range :
        ∑ k ∈ Finset.range m, (minpoly 𝔽 T).coeff (k + 1) • T ^ (k + 1) =
          ∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ k := by
      refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_Icc]
        omega
      · intro k₁ _ k₂ _ h
        omega
      · intro b hb
        simp only [Finset.mem_Icc] at hb
        refine ⟨b - 1, ?_, ?_⟩
        · simp only [Finset.mem_range]; omega
        · omega
      · intro k _; rfl
    rw [h_range, pow_zero, add_comm]
    congr 1
    simp [c₀, coeff_zero_eq_eval_zero]
  have h_sum_eq :
      ∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ k = -c₀ • (1 : V →ₗ[𝔽] V) := by
    have h_zero : aeval T (minpoly 𝔽 T) = 0 := minpoly.aeval 𝔽 T
    rw [h_sum_split] at h_zero
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_right h_zero
  have h_mul_left :
      T * ∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ (k - 1) =
        ∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [Algebra.mul_smul_comm, ← pow_succ']
    congr 2
    omega
  have h_mul_right :
      (∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ (k - 1)) * T =
        ∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ k := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_Icc] at hk
    rw [Algebra.smul_mul_assoc, ← pow_succ]
    congr 2
    omega
  have hTS : T * S = 1 := by
    calc
      T * S = (-c₀⁻¹) • (T * ∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ (k - 1)) := by
        simp [S, Algebra.mul_smul_comm]
      _ = (-c₀⁻¹) • (-c₀ • (1 : V →ₗ[𝔽] V)) := by rw [h_mul_left, h_sum_eq]
      _ = ((-c₀⁻¹) * (-c₀)) • (1 : V →ₗ[𝔽] V) := by rw [smul_smul]
      _ = 1 := by
        have h1 : (-c₀⁻¹) * (-c₀) = 1 := by
          rw [neg_mul_neg, inv_mul_cancel₀ hc0_ne]
        rw [h1, one_smul]
  have hST : S * T = 1 := by
    calc
      S * T = (-c₀⁻¹) • ((∑ k ∈ Finset.Icc 1 m, (minpoly 𝔽 T).coeff k • T ^ (k - 1)) * T) := by
        simp [S, Algebra.smul_mul_assoc]
      _ = (-c₀⁻¹) • (-c₀ • (1 : V →ₗ[𝔽] V)) := by rw [h_mul_right, h_sum_eq]
      _ = ((-c₀⁻¹) * (-c₀)) • (1 : V →ₗ[𝔽] V) := by rw [smul_smul]
      _ = 1 := by
        have h1 : (-c₀⁻¹) * (-c₀) = 1 := by
          rw [neg_mul_neg, inv_mul_cancel₀ hc0_ne]
        rw [h1, one_smul]
  exact ⟨hm_pos, hc0_ne, hTS, hST⟩

/--
Part 2 (Minimal Polynomial of `T⁻¹`): If `S` is the two-sided inverse of `T` on a nonzero
finite-dimensional vector space `V` over `𝔽`, then `minpoly 𝔽 S` is the normalized reciprocal
polynomial `c₀⁻¹ * ∑_{j=0}^m c_{m-j} X^j`, which has the same degree `m = deg(minpoly 𝔽 T)`.
-/
theorem minpoly_inv_eq_reciprocal
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V] [Nontrivial V]
    {T S : V →ₗ[𝔽] V}
    (hTS : T * S = 1)
    (hST : S * T = 1) :
    let m := (minpoly 𝔽 T).natDegree
    let c₀ := (minpoly 𝔽 T).eval 0
    minpoly 𝔽 S =
      C c₀⁻¹ * ∑ j ∈ Finset.range (m + 1), C ((minpoly 𝔽 T).coeff (m - j)) * X ^ j := by
  intro m c₀
  have hT_bij : Function.Bijective T := bijective_of_left_right_inv hTS hST
  have hc0_ne : c₀ ≠ 0 := by
    intro h0
    exact (not_invertible_iff_minpoly_eval_zero T).mpr h0 hT_bij
  let q : 𝔽[X] :=
    C c₀⁻¹ * ∑ j ∈ Finset.range (m + 1), C ((minpoly 𝔽 T).coeff (m - j)) * X ^ j
  have hq_coeff_m : q.coeff m = 1 := by
    simp only [q, coeff_C_mul, coeff_finset_sum']
    rw [Finset.sum_eq_single m]
    · simp [c₀, coeff_zero_eq_eval_zero, inv_mul_cancel₀ hc0_ne]
    · intro j _ hjm
      have hne : m ≠ j := Ne.symm hjm
      simp [hne]
    · intro hm
      exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m))).elim
  have hq_coeff_gt : ∀ n : ℕ, m < n → q.coeff n = 0 := by
    intro n hn
    simp only [q, coeff_C_mul, coeff_finset_sum']
    rw [Finset.sum_eq_zero]
    · simp
    · intro j hj
      have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hne : n ≠ j := by omega
      simp [hne]
  have hq_deg_le : q.natDegree ≤ m := by
    refine natDegree_le_iff_coeff_eq_zero.mpr hq_coeff_gt
  have hq_deg : q.natDegree = m := by
    apply le_antisymm hq_deg_le
    refine le_natDegree_of_ne_zero ?_
    rw [hq_coeff_m]
    exact one_ne_zero
  have hq_monic : q.Monic := by
    rw [Monic, leadingCoeff, hq_deg, hq_coeff_m]
  have hq_aeval_mul : aeval S q * T ^ m = 0 := by
    have h_expand :
        aeval S q * T ^ m =
          c₀⁻¹ • ∑ j ∈ Finset.range (m + 1),
            (minpoly 𝔽 T).coeff (m - j) • (S ^ j * T ^ m) := by
      simp only [q, map_mul, aeval_C, map_sum, aeval_X_pow, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, Finset.sum_mul]
    rw [h_expand]
    have h_terms :
        ∑ j ∈ Finset.range (m + 1), (minpoly 𝔽 T).coeff (m - j) • (S ^ j * T ^ m) =
          ∑ j ∈ Finset.range (m + 1), (minpoly 𝔽 T).coeff (m - j) • T ^ (m - j) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_le : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [inv_pow_mul_pow hST hj_le]
    rw [h_terms]
    have h_rev :
        ∑ j ∈ Finset.range (m + 1), (minpoly 𝔽 T).coeff (m - j) • T ^ (m - j) =
          aeval T (minpoly 𝔽 T) := by
      rw [aeval_eq_sum_range]
      exact Finset.sum_range_reflect (fun k => (minpoly 𝔽 T).coeff k • T ^ k) (m + 1)
    rw [h_rev, minpoly.aeval 𝔽 T, smul_zero]
  have hq_aeval : aeval S q = 0 := by
    calc
      aeval S q = aeval S q * (T ^ m * S ^ m) := by rw [inv_pow_cancel_right hTS m, mul_one]
      _ = (aeval S q * T ^ m) * S ^ m := by rw [mul_assoc]
      _ = 0 := by rw [hq_aeval_mul, zero_mul]
  have h_dvd : minpoly 𝔽 S ∣ q := minpoly.dvd 𝔽 S hq_aeval
  have h_deg_le : (minpoly 𝔽 S).natDegree ≤ m := by
    rw [← hq_deg]
    exact natDegree_le_of_dvd h_dvd hq_monic.ne_zero
  -- Reverse direction: deg(minpoly 𝔽 T) ≤ deg(minpoly 𝔽 S)
  have h_deg_sym : m ≤ (minpoly 𝔽 S).natDegree := by
    have hS_bij : Function.Bijective S := bijective_of_left_right_inv hST hTS
    let m' := (minpoly 𝔽 S).natDegree
    let c₀' := (minpoly 𝔽 S).eval 0
    have hc0'_ne : c₀' ≠ 0 := by
      intro h0
      exact (not_invertible_iff_minpoly_eval_zero S).mpr h0 hS_bij
    let q' : 𝔽[X] :=
      C c₀'⁻¹ * ∑ j ∈ Finset.range (m' + 1), C ((minpoly 𝔽 S).coeff (m' - j)) * X ^ j
    have hq'_coeff_m' : q'.coeff m' = 1 := by
      simp only [q', coeff_C_mul, coeff_finset_sum']
      rw [Finset.sum_eq_single m']
      · simp [c₀', coeff_zero_eq_eval_zero, inv_mul_cancel₀ hc0'_ne]
      · intro j _ hjm
        have hne : m' ≠ j := Ne.symm hjm
        simp [hne]
      · intro hm
        exact (hm (Finset.mem_range.mpr (Nat.lt_succ_self m'))).elim
    have hq'_deg_le : q'.natDegree ≤ m' := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
      simp only [q', coeff_C_mul, coeff_finset_sum']
      rw [Finset.sum_eq_zero]
      · simp
      · intro j hj
        have hj_le : j ≤ m' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hne : n ≠ j := by omega
        simp [hne]
    have hq'_deg : q'.natDegree = m' := by
      apply le_antisymm hq'_deg_le
      refine le_natDegree_of_ne_zero ?_
      rw [hq'_coeff_m']
      exact one_ne_zero
    have hq'_monic : q'.Monic := by
      rw [Monic, leadingCoeff, hq'_deg, hq'_coeff_m']
    have hq'_aeval_mul : aeval T q' * S ^ m' = 0 := by
      have h_expand :
          aeval T q' * S ^ m' =
            c₀'⁻¹ • ∑ j ∈ Finset.range (m' + 1),
              (minpoly 𝔽 S).coeff (m' - j) • (T ^ j * S ^ m') := by
        simp only [q', map_mul, aeval_C, map_sum, aeval_X_pow, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, Finset.sum_mul]
      rw [h_expand]
      have h_terms :
          ∑ j ∈ Finset.range (m' + 1), (minpoly 𝔽 S).coeff (m' - j) • (T ^ j * S ^ m') =
            ∑ j ∈ Finset.range (m' + 1), (minpoly 𝔽 S).coeff (m' - j) • S ^ (m' - j) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj_le : j ≤ m' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [inv_pow_mul_pow hTS hj_le]
      rw [h_terms]
      have h_rev :
          ∑ j ∈ Finset.range (m' + 1), (minpoly 𝔽 S).coeff (m' - j) • S ^ (m' - j) =
            aeval S (minpoly 𝔽 S) := by
        rw [aeval_eq_sum_range]
        exact Finset.sum_range_reflect (fun k => (minpoly 𝔽 S).coeff k • S ^ k) (m' + 1)
      rw [h_rev, minpoly.aeval 𝔽 S, smul_zero]
    have hq'_aeval : aeval T q' = 0 := by
      calc
        aeval T q' = aeval T q' * (S ^ m' * T ^ m') := by
          rw [inv_pow_cancel_right hST m', mul_one]
        _ = (aeval T q' * S ^ m') * T ^ m' := by rw [mul_assoc]
        _ = 0 := by rw [hq'_aeval_mul, zero_mul]
    have h_dvd' : minpoly 𝔽 T ∣ q' := minpoly.dvd 𝔽 T hq'_aeval
    exact le_trans (natDegree_le_of_dvd h_dvd' hq'_monic.ne_zero) (le_of_eq hq'_deg)
  have h_deg_eq : q.natDegree = (minpoly 𝔽 S).natDegree :=
    le_antisymm (by rw [hq_deg]; exact h_deg_sym) (by rw [hq_deg]; exact h_deg_le)
  have hS_monic : (minpoly 𝔽 S).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral S)
  rcases h_dvd with ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hr
    exact hq_monic.ne_zero hr
  have hr_monic : r.Monic := by
    have hlc : q.leadingCoeff = (minpoly 𝔽 S).leadingCoeff * r.leadingCoeff := by
      rw [hr, leadingCoeff_mul]
    rw [hq_monic.leadingCoeff, hS_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hr_deg : r.natDegree = 0 := by
    have hd : q.natDegree = (minpoly 𝔽 S).natDegree + r.natDegree := by
      rw [hr, natDegree_mul hS_monic.ne_zero hr_ne]
    omega
  rw [eq_one_of_monic_natDegree_zero hr_monic hr_deg, mul_one] at hr
  exact hr.symm

/--
Part 3: For a linear operator `T` on a finite-dimensional vector space `V` of dimension
`n = Module.finrank 𝔽 V` over `𝔽`, `T` is invertible if and only if `I_V ∈ span(T, T^2, ..., T^n)`.
-/
theorem invertible_iff_one_mem_span_powers
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V) :
    Function.Bijective T ↔
      (1 : V →ₗ[𝔽] V) ∈
        Submodule.span 𝔽 (Set.range fun k : Fin (Module.finrank 𝔽 V) => T ^ (k.val + 1)) := by
  by_cases hV : Subsingleton V
  · constructor
    · intro _
      have h1 : (1 : V →ₗ[𝔽] V) = 0 := by ext v; exact Subsingleton.elim _ _
      rw [h1]
      exact Submodule.zero_mem _
    · intro _
      exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hV
    constructor
    · intro hT
      have ⟨hm_pos, hc0_ne, hTS, _⟩ := inv_eq_polynomial_formula_of_minpoly T hT
      let m := (minpoly 𝔽 T).natDegree
      let c₀ := (minpoly 𝔽 T).eval 0
      have hm_le : m ≤ Module.finrank 𝔽 V := by
        calc
          (minpoly 𝔽 T).natDegree ≤ T.charpoly.natDegree :=
            Polynomial.natDegree_le_natDegree
              (minpoly.min 𝔽 T T.charpoly_monic (LinearMap.aeval_self_charpoly T))
          _ = Module.finrank 𝔽 V := LinearMap.charpoly_natDegree T
      have h1 :
          (1 : V →ₗ[𝔽] V) =
            ∑ k ∈ Finset.Icc 1 m, (-c₀⁻¹ * (minpoly 𝔽 T).coeff k) • T ^ k := by
        rw [← hTS]
        simp only [Algebra.mul_smul_comm, Finset.mul_sum, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun k hk => ?_
        simp only [Finset.mem_Icc] at hk
        rw [← pow_succ']
        congr 2
        omega
      rw [h1]
      refine Submodule.sum_mem _ fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      refine Submodule.smul_mem _ _ ?_
      refine Submodule.subset_span ?_
      have hk_le : k ≤ Module.finrank 𝔽 V := le_trans hk.2 hm_le
      refine ⟨⟨k - 1, by omega⟩, ?_⟩
      exact congrArg (T ^ ·) (Nat.sub_add_cancel hk.1)
    · intro h_mem
      rw [Submodule.mem_span_range_iff_exists_fun] at h_mem
      rcases h_mem with ⟨b, hb⟩
      let B : V →ₗ[𝔽] V := ∑ k : Fin (Module.finrank 𝔽 V), b k • T ^ k.val
      have hTB : T * B = 1 := by
        calc
          T * B = ∑ k : Fin (Module.finrank 𝔽 V), b k • (T * T ^ k.val) := by
            simp [B, Finset.mul_sum, Algebra.mul_smul_comm]
          _ = ∑ k : Fin (Module.finrank 𝔽 V), b k • T ^ (k.val + 1) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← pow_succ']
          _ = 1 := hb
      have hBT : B * T = 1 := by
        calc
          B * T = ∑ k : Fin (Module.finrank 𝔽 V), b k • (T ^ k.val * T) := by
            simp [B, Finset.sum_mul, Algebra.smul_mul_assoc]
          _ = ∑ k : Fin (Module.finrank 𝔽 V), b k • T ^ (k.val + 1) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← pow_succ]
          _ = 1 := hb
      exact bijective_of_left_right_inv hTB hBT

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all parts hold non-trivially on `ℝ × ℝ` with `T(x₁, x₂) = (x₁ + x₂, 2x₂)`.
-/
lemma invertibility_and_polynomial_inverse_witness :
    ∃ (T S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      Function.Bijective T ∧
      T * S = 1 ∧
      S * T = 1 ∧
      (minpoly ℝ T).eval 0 ≠ 0 ∧
      (1 : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) ∈
        Submodule.span ℝ (Set.range fun k : Fin (Module.finrank ℝ (ℝ × ℝ)) => T ^ (k.val + 1)) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 + p.2, 2 * p.2)
      map_add' := fun p q => by ext <;> dsimp <;> ring
      map_smul' := fun c p => by ext <;> dsimp <;> ring }
  let S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.1 - (1 / 2 : ℝ) * p.2, (1 / 2 : ℝ) * p.2)
      map_add' := fun p q => by ext <;> dsimp <;> ring
      map_smul' := fun c p => by ext <;> dsimp <;> ring }
  have hTS : T * S = 1 := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change T (S (x, y)) = (x, y)
    exact Prod.ext (by dsimp [T, S]; ring) (by dsimp [T, S]; ring)
  have hST : S * T = 1 := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change S (T (x, y)) = (x, y)
    exact Prod.ext (by dsimp [T, S]; ring) (by dsimp [T, S]; ring)
  have hT : Function.Bijective T := bijective_of_left_right_inv hTS hST
  have hc0 : (minpoly ℝ T).eval 0 ≠ 0 := by
    intro h0
    exact (not_invertible_iff_minpoly_eval_zero T).mpr h0 hT
  have h_span := (invertible_iff_one_mem_span_powers T).mp hT
  exact ⟨T, S, hT, hTS, hST, hc0, h_span⟩

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2

-- Zone 7: Guarded Axiom Inspection (Strict Standard Kernel Only)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.not_invertible_iff_minpoly_eval_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.not_invertible_iff_minpoly_eval_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.inv_eq_polynomial_formula_of_minpoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.inv_eq_polynomial_formula_of_minpoly

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.minpoly_inv_eq_reciprocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.minpoly_inv_eq_reciprocal

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.invertible_iff_one_mem_span_powers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.invertible_iff_one_mem_span_powers
