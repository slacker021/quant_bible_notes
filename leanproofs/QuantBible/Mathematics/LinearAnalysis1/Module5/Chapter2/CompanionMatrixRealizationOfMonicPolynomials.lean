-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Matrix.ToLin
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceUniquenessAndDegreeBoundOfTheMinimalPolynomial

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 — The Minimal Polynomial
# Target: Theorem: Companion Matrix Realization of Monic Polynomials
# Markdown Proof: [[Proof of Companion Matrix Realization of Monic Polynomials]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: The scalar field `F` is generalized from `ℝ` and `ℂ` to any
  `[Field F]`. The positive integer `n ≥ 1` is represented as `n : ℕ` with `hn : 0 < n`,
  and the monic polynomial `p(z) = a₀ + a₁ z + ... + a_{n-1} z^{n-1} + z^n` is represented
  as `p : Polynomial F` with `hp : p.Monic` and `hdeg : p.natDegree = n`.
  The operator `T` acts on `Fin n → F` via `Matrix.toLin' (companionMatrix n p)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2

-- Zone 3: Companion Matrix and Associated Linear Operator
/--
The `n × n` companion matrix `C(p)` of a polynomial `p ∈ Polynomial F` (with `0`-based indices):
column `j` for `j + 1 < n` is the standard basis vector `e_{j+1}`, and the last column `j = n - 1`
contains `-p.coeff i` in row `i`.
-/
def companionMatrix
    {F : Type*} [Field F]
    (n : ℕ) (p : Polynomial F) : Matrix (Fin n) (Fin n) F :=
  fun i j =>
    if j.val + 1 < n then
      if i.val = j.val + 1 then 1 else 0
    else
      -p.coeff i.val

/--
The linear operator `T ∈ Module.End F (Fin n → F)` whose matrix in the standard basis
is `companionMatrix n p`.
-/
def companionEnd
    {F : Type*} [Field F]
    (n : ℕ) (p : Polynomial F) : Module.End F (Fin n → F) :=
  Matrix.toLin' (companionMatrix n p)

-- Zone 4: Private Helper Lemmas
private lemma companionEnd_apply_single_lt
    {F : Type*} [Field F]
    (n : ℕ) (p : Polynomial F) (k : Fin n) (hk : k.val + 1 < n) :
    companionEnd n p (Pi.single k 1) = Pi.single ⟨k.val + 1, hk⟩ 1 := by
  ext i
  simp [companionEnd, companionMatrix, Matrix.mulVec, dotProduct,
    Pi.single_apply, hk]
  by_cases hi : i.val = k.val + 1
  · simp [hi, Fin.ext_iff]
  · simp [hi, Fin.ext_iff]

private lemma companionEnd_apply_single_last
    {F : Type*} [Field F]
    (n : ℕ) (p : Polynomial F) (k : Fin n) (hk : k.val + 1 = n) :
    companionEnd n p (Pi.single k 1) = fun i => -p.coeff i.val := by
  ext i
  have hnot : ¬ (k.val + 1 < n) := by omega
  simp [companionEnd, companionMatrix, Matrix.mulVec, dotProduct,
    Pi.single_apply, hnot]

private lemma companionEnd_pow_e0
    {F : Type*} [Field F]
    (n : ℕ) (hn : 0 < n) (p : Polynomial F) :
    ∀ k : ℕ, (hk : k < n) →
      (companionEnd n p ^ k) (Pi.single ⟨0, hn⟩ 1) = Pi.single ⟨k, hk⟩ 1
  | 0, _ => by simp
  | k + 1, hk => by
    have hkn : k < n := Nat.lt_of_succ_lt hk
    rw [pow_succ', mul_apply_eq_comp, companionEnd_pow_e0 n hn p k hkn]
    exact companionEnd_apply_single_lt n p ⟨k, hkn⟩ hk

private lemma aeval_apply_eq_sum
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (v : V) (q : Polynomial F) :
    Polynomial.aeval T q v =
      ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • (T ^ i) v := by
  have hq : q = ∑ i ∈ Finset.range (q.natDegree + 1), Polynomial.monomial i (q.coeff i) := by
    exact q.as_sum_range_C_mul_X_pow.trans (by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Polynomial.C_mul_X_pow_eq_monomial])
  conv_lhs => rw [hq]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one]

private lemma companionEnd_aeval_comm
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (p : Polynomial F) (k : ℕ) (v : V) :
    Polynomial.aeval T p ((T ^ k) v) = (T ^ k) (Polynomial.aeval T p v) := by
  have hcomm : Polynomial.aeval T p * T ^ k = T ^ k * Polynomial.aeval T p := by
    rw [show T ^ k = Polynomial.aeval T ((Polynomial.X : Polynomial F) ^ k) by simp]
    rw [← map_mul, mul_comm, map_mul]
  exact congr_fun (congr_arg (fun f : Module.End F V => (f : V → V)) hcomm) v

-- Zone 5: Primary Target Theorem
/--
For any field `F`, any `n ≥ 1`, and any monic polynomial `p ∈ Polynomial F` of degree `n`,
the minimal polynomial of the companion operator `companionEnd n p` on `Fin n → F` is `p`.
-/
theorem companion_matrix_realization
    {F : Type*} [Field F]
    (n : ℕ) (hn : 0 < n)
    (p : Polynomial F) (hp : p.Monic) (hdeg : p.natDegree = n) :
    IsMinimalPoly (companionEnd n p) p := by
  let T : Module.End F (Fin n → F) := companionEnd n p
  let e0 : Fin n → F := Pi.single ⟨0, hn⟩ 1
  -- Step 1: p(T)(e₀) = 0
  have hp_e0 : Polynomial.aeval T p e0 = 0 := by
    rw [aeval_apply_eq_sum, hdeg, Finset.sum_range_succ]
    have hlead : p.coeff n = 1 := by rw [← hdeg]; exact hp.coeff_natDegree
    have hTn : (T ^ n) e0 = fun i => -p.coeff i.val := by
      have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
      have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      have hpow_n : T ^ n = T * T ^ (n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hn]
      rw [hpow_n, mul_apply_eq_comp]
      rw [companionEnd_pow_e0 n hn p (n - 1) hn1]
      exact companionEnd_apply_single_last n p ⟨n - 1, hn1⟩ heq.symm
    ext i
    rw [Pi.add_apply, hlead, one_smul, hTn, Pi.zero_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i.val]
    · rw [companionEnd_pow_e0 n hn p i.val i.isLt]
      simp
    · intro j hj hne
      have hjn : j < n := Finset.mem_range.mp hj
      rw [companionEnd_pow_e0 n hn p j hjn]
      have hfin : (⟨j, hjn⟩ : Fin n) ≠ i := fun h => hne (congr_arg Fin.val h)
      simp [hfin.symm]
    · intro hi
      exact absurd (Finset.mem_range.mpr i.isLt) hi
  -- Step 2: p(T) = 0 on all of Fin n → F (since e_k = T^k e₀ and p(T) commutes with T^k)
  have hp_ann : Polynomial.aeval T p = 0 := by
    apply LinearMap.ext
    intro v
    have hv : v = ∑ k : Fin n, v k • Pi.single k 1 := by
      ext i
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hv, map_sum]
    simp only [map_smul, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hk : Polynomial.aeval T p (Pi.single k 1) = 0 := by
      rw [← companionEnd_pow_e0 n hn p k.val k.isLt, companionEnd_aeval_comm, hp_e0, map_zero]
    rw [hk, smul_zero]
  -- Step 3: Minimality via linear independence of e₀, T e₀, ..., T^{n-1} e₀
  have hp_min : ∀ q : Polynomial F, q.Monic → Polynomial.aeval T q = 0 →
      p.natDegree ≤ q.natDegree := by
    intro q hqm hqa
    rw [hdeg]
    by_contra hlt
    push Not at hlt
    have hq_e0 : Polynomial.aeval T q e0 = 0 := by
      rw [hqa, LinearMap.zero_apply]
    rw [aeval_apply_eq_sum] at hq_e0
    have hcoord := congr_fun hq_e0 ⟨q.natDegree, hlt⟩
    rw [Pi.zero_apply, Finset.sum_apply] at hcoord
    rw [Finset.sum_eq_single q.natDegree] at hcoord
    · rw [Pi.smul_apply, smul_eq_mul, companionEnd_pow_e0 n hn p q.natDegree hlt] at hcoord
      simp only [Pi.single_eq_same, mul_one] at hcoord
      rw [hqm.coeff_natDegree] at hcoord
      exact one_ne_zero hcoord
    · intro j hj hne
      have hjn' : j < n := by
        have := Finset.mem_range.mp hj
        omega
      rw [Pi.smul_apply, smul_eq_mul, companionEnd_pow_e0 n hn p j hjn']
      have hfin : (⟨j, hjn'⟩ : Fin n) ≠ ⟨q.natDegree, hlt⟩ :=
        fun h => hne (congr_arg Fin.val h)
      simp [hfin.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self q.natDegree)) hmem
  exact ⟨hp, hp_ann, hp_min⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-degenerate witness with `n = 2` over `ℝ` and `p(X) = -3 + 2X + X²`,
matching the Markdown witness `C(p) = [[0, 3], [1, -2]]`.
-/
lemma companion_matrix_realization_witness :
    ∃ (p : Polynomial ℝ),
      p.Monic ∧
      p.natDegree = 2 ∧
      IsMinimalPoly (companionEnd 2 p) p := by
  let p : Polynomial ℝ := Polynomial.X ^ 2 + 2 * Polynomial.X - 3
  have hp_deg : p.natDegree = 2 := by
    have h1 : (Polynomial.X ^ 2 + 2 * Polynomial.X : Polynomial ℝ).natDegree = 2 := by
      have hX2 : (Polynomial.X ^ 2 : Polynomial ℝ).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have h2X : (2 * Polynomial.X : Polynomial ℝ).natDegree ≤ 1 := by
        have := Polynomial.natDegree_mul_le (p := (2 : Polynomial ℝ)) (q := Polynomial.X)
        simp only [Polynomial.natDegree_ofNat, Polynomial.natDegree_X, zero_add] at this
        exact this
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by omega), hX2]
    have h3 : (3 : Polynomial ℝ).natDegree = 0 := Polynomial.natDegree_ofNat 3
    exact (Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega)).trans h1
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_deg]
    simp [p, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  exact ⟨p, hp_monic, hp_deg, companion_matrix_realization 2 (by norm_num) p hp_monic hp_deg⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.companion_matrix_realization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms companion_matrix_realization

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.companion_matrix_realization_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms companion_matrix_realization_witness

end QuantBible.LinearAnalysis1.Module5.Chapter2
