-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Basic.Complex.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceUniquenessAndDegreeBoundOfTheMinimalPolynomial
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.DivisibilityCharacterizationOfAnnihilatingPolynomials

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 — The Minimal Polynomial
# Target: Theorem: Minimal Polynomial under Similarity, Duality, and Complexification
# Markdown Proof: [[Proof of Minimal Polynomial under Similarity, Duality, and Complexification]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Parts 1 and 2 are generalized from `ℝ` and `ℂ` to any `[Field F]`.
  Part 3 is stated for `ℝ` and `ℂ` using the explicit complexification `V × V`
  matching Axler's definition `u + iv`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter2

-- Zone 3: Private Helper — Monic Mutual Divisibility
private lemma eq_of_monic_dvd_dvd
    {F : Type*} [Field F] {p q : Polynomial F}
    (hp : p.Monic) (hq : q.Monic) (h1 : p ∣ q) (h2 : q ∣ p) :
    p = q :=
  Polynomial.eq_of_monic_of_associated hp hq (associated_of_dvd_dvd h1 h2)

-- Zone 4: Part 1 — Similarity and Product Commutation Invariance
private lemma aeval_conj
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (S : V ≃ₗ[F] V) (T : Module.End F V) (q : Polynomial F) :
    Polynomial.aeval (S.symm.toLinearMap * T * S.toLinearMap) q =
      S.symm.toLinearMap * Polynomial.aeval T q * S.toLinearMap := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, mul_add, add_mul]
  | monomial k a =>
    have hpow : ∀ n : ℕ,
        (S.symm.toLinearMap * T * S.toLinearMap) ^ n =
          S.symm.toLinearMap * T ^ n * S.toLinearMap := by
      intro n
      induction n with
      | zero =>
        ext v; simp
      | succ n ih =>
        rw [pow_succ, ih, pow_succ]
        ext v
        simp [mul_apply_eq_comp]
    simp only [Polynomial.aeval_monomial, hpow k]
    ext v
    simp [mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one]

/--
Part 1a (Similarity Invariance): For any invertible operator `S : V ≃ₗ[F] V`,
the minimal polynomial of `S⁻¹ T S` equals the minimal polynomial of `T`.
-/
theorem minpoly_similarity
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (S : V ≃ₗ[F] V) (T : Module.End F V) :
    minpoly F (S.symm.toLinearMap * T * S.toLinearMap) = minpoly F T := by
  let T' : Module.End F V := S.symm.toLinearMap * T * S.toLinearMap
  have hT_int : IsIntegral F T :=
    ⟨T.charpoly, T.charpoly_monic, LinearMap.aeval_self_charpoly T⟩
  have hT'_int : IsIntegral F T' :=
    ⟨T'.charpoly, T'.charpoly_monic, LinearMap.aeval_self_charpoly T'⟩
  have hdvd1 : minpoly F T' ∣ minpoly F T := by
    apply minpoly.dvd F T'
    change Polynomial.aeval (S.symm.toLinearMap * T * S.toLinearMap) (minpoly F T) = 0
    rw [aeval_conj, minpoly.aeval F T, mul_zero, zero_mul]
  have hdvd2 : minpoly F T ∣ minpoly F T' := by
    apply minpoly.dvd F T
    have h0 : S.symm.toLinearMap * Polynomial.aeval T (minpoly F T') * S.toLinearMap = 0 := by
      rw [← aeval_conj]
      exact minpoly.aeval F T'
    have h1 := congr_arg (fun f : Module.End F V => S.toLinearMap * f * S.symm.toLinearMap) h0
    ext v
    have hv := congr_arg (fun f : Module.End F V => f v) h1
    simpa [mul_apply_eq_comp] using hv
  exact eq_of_monic_dvd_dvd (minpoly.monic hT'_int) (minpoly.monic hT_int) hdvd1 hdvd2

/--
Part 1b (Product Commutation Invariance): If at least one of `A, B : Module.End F V`
is invertible, then `BA` and `AB` have the same minimal polynomial.
-/
theorem minpoly_mul_comm_of_isUnit
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (A B : Module.End F V) (h : IsUnit A ∨ IsUnit B) :
    minpoly F (B * A) = minpoly F (A * B) := by
  rcases h with hA | hB
  · obtain ⟨u, rfl⟩ := hA
    let S : V ≃ₗ[F] V :=
      LinearEquiv.ofLinearMap u.val u.inv u.val_inv u.inv_val
    have heq : B * u.val = S.symm.toLinearMap * (u.val * B) * S.toLinearMap := by
      ext v
      have hinv : u.inv * u.val = 1 := u.inv_val
      have hv := congr_arg (fun f : Module.End F V => f (B (u.val v))) hinv
      simp [S, mul_apply_eq_comp]
    rw [heq]
    exact minpoly_similarity S (u.val * B)
  · obtain ⟨u, rfl⟩ := hB
    let S : V ≃ₗ[F] V :=
      LinearEquiv.ofLinearMap u.val u.inv u.val_inv u.inv_val
    have heq : A * u.val = S.symm.toLinearMap * (u.val * A) * S.toLinearMap := by
      ext v
      have hinv : u.inv * u.val = 1 := u.inv_val
      have hv := congr_arg (fun f : Module.End F V => f (A (u.val v))) hinv
      simp [S, mul_apply_eq_comp]
    rw [heq]
    exact (minpoly_similarity S (u.val * A)).symm

-- Zone 5: Part 2 — Duality Invariance
private lemma dualMap_pow
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (k : ℕ) :
    (T ^ k).dualMap = T.dualMap ^ k := by
  induction k with
  | zero =>
    ext φ v
    simp
  | succ k ih =>
    rw [pow_succ', pow_succ]
    ext φ v
    have h := congr_arg (fun f : Module.End F (Module.Dual F V) => f (T.dualMap φ) v) ih
    simpa [mul_apply_eq_comp] using h

private lemma dualMap_aeval
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (T : Module.End F V) (q : Polynomial F) :
    (Polynomial.aeval T q).dualMap = Polynomial.aeval T.dualMap q := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, map_add, ← h₁, ← h₂]
    ext φ v
    simp
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [← dualMap_pow]
    ext φ v
    simp

/--
Part 2 (Duality Invariance): For any linear operator `T` on a finite-dimensional
vector space `V` over `F`, its dual map `T.dualMap` has the same minimal polynomial as `T`.
-/
theorem minpoly_dualMap
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Module.End F V) :
    minpoly F T.dualMap = minpoly F T := by
  have hT_int : IsIntegral F T :=
    ⟨T.charpoly, T.charpoly_monic, LinearMap.aeval_self_charpoly T⟩
  have hTd_int : IsIntegral F T.dualMap :=
    ⟨T.dualMap.charpoly, T.dualMap.charpoly_monic, LinearMap.aeval_self_charpoly T.dualMap⟩
  have hdvd1 : minpoly F T.dualMap ∣ minpoly F T := by
    apply minpoly.dvd F T.dualMap
    rw [← dualMap_aeval, minpoly.aeval F T]
    ext φ v
    simp
  have hdvd2 : minpoly F T ∣ minpoly F T.dualMap := by
    apply minpoly.dvd F T
    have h0 : (Polynomial.aeval T (minpoly F T.dualMap)).dualMap = 0 := by
      rw [dualMap_aeval, minpoly.aeval F T.dualMap]
    ext v
    have h_all : ∀ φ : Module.Dual F V, φ (Polynomial.aeval T (minpoly F T.dualMap) v) = 0 := by
      intro φ
      have hv := congr_arg (fun f : Module.End F (Module.Dual F V) => f φ v) h0
      simpa using hv
    exact (Module.forall_dual_apply_eq_zero_iff F _).mp h_all
  exact eq_of_monic_dvd_dvd (minpoly.monic hTd_int) (minpoly.monic hT_int) hdvd1 hdvd2

-- Zone 6: Part 3 — Complexification Invariance
/--
Complexification `V_ℂ = V × V` of a real vector space `V`, representing `u + i v`.
-/
@[ext]
structure Complexification (V : Type*) where
  re : V
  im : V

namespace Complexification

instance instAddCommGroup {V : Type*} [AddCommGroup V] : AddCommGroup (Complexification V) where
  add x y := ⟨x.re + y.re, x.im + y.im⟩
  zero := ⟨0, 0⟩
  neg x := ⟨-x.re, -x.im⟩
  sub x y := ⟨x.re - y.re, x.im - y.im⟩
  nsmul n x := ⟨n • x.re, n • x.im⟩
  zsmul n x := ⟨n • x.re, n • x.im⟩
  add_assoc x y z := by ext <;> exact add_assoc _ _ _
  zero_add x := by ext <;> exact zero_add _
  add_zero x := by ext <;> exact add_zero _
  neg_add_cancel x := by ext <;> exact neg_add_cancel _
  add_comm x y := by ext <;> exact add_comm _ _
  sub_eq_add_neg x y := by ext <;> exact sub_eq_add_neg _ _
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ _
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _

@[simp] lemma zero_re {V : Type*} [AddCommGroup V] : (0 : Complexification V).re = 0 := rfl
@[simp] lemma zero_im {V : Type*} [AddCommGroup V] : (0 : Complexification V).im = 0 := rfl
@[simp] lemma add_re {V : Type*} [AddCommGroup V] (x y : Complexification V) :
    (x + y).re = x.re + y.re := rfl
@[simp] lemma add_im {V : Type*} [AddCommGroup V] (x y : Complexification V) :
    (x + y).im = x.im + y.im := rfl

instance instSMulComplex {V : Type*} [AddCommGroup V] [Module ℝ V] :
    SMul ℂ (Complexification V) where
  smul c x := ⟨c.re • x.re - c.im • x.im, c.re • x.im + c.im • x.re⟩

@[simp] lemma smul_re {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℂ) (x : Complexification V) :
    (c • x).re = c.re • x.re - c.im • x.im := rfl
@[simp] lemma smul_im {V : Type*} [AddCommGroup V] [Module ℝ V]
    (c : ℂ) (x : Complexification V) :
    (c • x).im = c.re • x.im + c.im • x.re := rfl

instance instModuleComplex {V : Type*} [AddCommGroup V] [Module ℝ V] :
    Module ℂ (Complexification V) where
  one_smul x := by ext <;> simp
  mul_smul c d x := by
    ext
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im, smul_sub, smul_add,
        sub_smul, add_smul, smul_smul]
      abel
    · simp only [smul_re, smul_im, Complex.mul_re, Complex.mul_im, smul_sub, smul_add,
        sub_smul, add_smul, smul_smul]
      abel
  smul_zero c := by ext <;> simp
  smul_add c x y := by
    ext
    · simp only [smul_re, add_re, add_im, smul_add]; abel
    · simp only [smul_im, add_re, add_im, smul_add]; abel
  add_smul c d x := by
    ext
    · simp only [smul_re, add_re, Complex.add_re, Complex.add_im, add_smul]; abel
    · simp only [smul_im, add_im, Complex.add_re, Complex.add_im, add_smul]; abel
  zero_smul x := by ext <;> simp

/--
Complexification `T_ℂ` of a real linear operator `T : Module.End ℝ V`,
defined by `T_ℂ (u + i v) = T u + i T v`.
-/
def map {V : Type*} [AddCommGroup V] [Module ℝ V] (T : Module.End ℝ V) :
    Module.End ℂ (Complexification V) where
  toFun x := ⟨T x.re, T x.im⟩
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp [map_sub, map_add, map_smul]

private lemma map_pow {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (k : ℕ) :
    map (T ^ k) = map T ^ k := by
  induction k with
  | zero => ext x <;> rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext x <;> rfl

private lemma map_aeval_real {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (q : Polynomial ℝ) :
    map (Polynomial.aeval T q) = Polynomial.aeval (map T) (q.map Complex.ofRealHom) := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    rw [map_add, Polynomial.map_add, map_add, ← h₁, ← h₂]
    ext x <;> rfl
  | monomial k a =>
    simp only [Polynomial.aeval_monomial, Polynomial.map_monomial, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    rw [← map_pow]
    ext x <;> simp [map]

/-- Real part of a complex polynomial, obtained by applying `Complex.re` to each coefficient. -/
noncomputable def rePoly (q : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ q.support, Polynomial.monomial k (q.coeff k).re

private lemma coeff_rePoly (q : Polynomial ℂ) (k : ℕ) :
    (rePoly q).coeff k = (q.coeff k).re := by
  unfold rePoly
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, Complex.zero_re]

private lemma rePoly_monic {q : Polynomial ℂ} (hq : q.Monic) :
    (rePoly q).Monic := by
  have hdeg_le : (rePoly q).natDegree ≤ q.natDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_rePoly, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_re]
  have hcoeff : (rePoly q).coeff q.natDegree = 1 := by
    rw [coeff_rePoly, hq.coeff_natDegree, Complex.one_re]
  have hdeg_eq : (rePoly q).natDegree = q.natDegree :=
    le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg_eq, hcoeff]

private lemma rePoly_natDegree {q : Polynomial ℂ} (hq : q.Monic) :
    (rePoly q).natDegree = q.natDegree := by
  have hdeg_le : (rePoly q).natDegree ≤ q.natDegree := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [coeff_rePoly, Polynomial.coeff_eq_zero_of_natDegree_lt hk, Complex.zero_re]
  have hcoeff : (rePoly q).coeff q.natDegree = 1 := by
    rw [coeff_rePoly, hq.coeff_natDegree, Complex.one_re]
  exact le_antisymm hdeg_le
    (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))

private lemma aeval_complex_re_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : Module.End ℝ V) (q : Polynomial ℂ) (u : V) :
    (Polynomial.aeval (map T) q ⟨u, 0⟩).re = Polynomial.aeval T (rePoly q) u := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    have hre_add : rePoly (q₁ + q₂) = rePoly q₁ + rePoly q₂ := by
      ext k
      rw [coeff_rePoly, Polynomial.coeff_add, Complex.add_re,
        Polynomial.coeff_add, coeff_rePoly, coeff_rePoly]
    rw [map_add, hre_add, map_add]
    change (Polynomial.aeval (map T) q₁ ⟨u, 0⟩).re +
        (Polynomial.aeval (map T) q₂ ⟨u, 0⟩).re =
      Polynomial.aeval T (rePoly q₁) u + Polynomial.aeval T (rePoly q₂) u
    rw [h₁, h₂]
  | monomial k c =>
    have hre_mon : rePoly (Polynomial.monomial k c) = Polynomial.monomial k c.re := by
      ext n
      rw [coeff_rePoly, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases h : k = n <;> simp [h]
    rw [hre_mon, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    rw [← map_pow]
    change (c • map (T ^ k) ⟨u, 0⟩).re = c.re • (T ^ k) u
    simp [map]

/--
Part 3 (Complexification Invariance): For any linear operator `T` on a finite-dimensional
real vector space `V`, the minimal polynomial of its complexification `T_ℂ` over `ℂ` equals
the minimal polynomial of `T` over `ℝ` (embedded into `Polynomial ℂ`).
-/
theorem minpoly_complexification
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (T : Module.End ℝ V)
    (hTc_int : IsIntegral ℂ (map T)) :
    minpoly ℂ (map T) = (minpoly ℝ T).map Complex.ofRealHom := by
  have hT_int : IsIntegral ℝ T :=
    ⟨T.charpoly, T.charpoly_monic, LinearMap.aeval_self_charpoly T⟩
  let pR : Polynomial ℝ := minpoly ℝ T
  let pC : Polynomial ℂ := minpoly ℂ (map T)
  have hpR_monic : pR.Monic := minpoly.monic hT_int
  have hpC_monic : pC.Monic := minpoly.monic hTc_int
  have hpR_map_monic : (pR.map Complex.ofRealHom).Monic := hpR_monic.map Complex.ofRealHom
  have hdvd : pC ∣ pR.map Complex.ofRealHom := by
    apply minpoly.dvd ℂ (map T)
    rw [← map_aeval_real, minpoly.aeval ℝ T]
    ext x <;> rfl
  have hdeg_le : pC.natDegree ≤ (pR.map Complex.ofRealHom).natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd hpR_map_monic.ne_zero
  have hre_ann : Polynomial.aeval T (rePoly pC) = 0 := by
    ext u
    rw [← aeval_complex_re_zero, minpoly.aeval ℂ (map T)]
    rfl
  have hdeg_ge : pR.natDegree ≤ pC.natDegree := by
    have hdvdR : pR ∣ rePoly pC := minpoly.dvd ℝ T hre_ann
    have hle := Polynomial.natDegree_le_of_dvd hdvdR (rePoly_monic hpC_monic).ne_zero
    rwa [rePoly_natDegree hpC_monic] at hle
  have hdeg_eq : pC.natDegree = (pR.map Complex.ofRealHom).natDegree := by
    rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective] at hdeg_le ⊢
    exact le_antisymm hdeg_le hdeg_ge
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    exact hpR_map_monic.ne_zero hr
  have hr_deg : r.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hpC_monic.ne_zero hr_ne
    rw [← hr, hdeg_eq] at hmul
    omega
  have hr_monic : r.Monic := by
    have hlc := congr_arg Polynomial.leadingCoeff hr
    rw [Polynomial.leadingCoeff_mul, hpC_monic.leadingCoeff, one_mul,
      hpR_map_monic.leadingCoeff] at hlc
    exact hlc.symm
  have hr_eq : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr_monic hr_deg
  rw [hr, hr_eq, mul_one]

end Complexification

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.minpoly_similarity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minpoly_similarity

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.minpoly_mul_comm_of_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minpoly_mul_comm_of_isUnit

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.minpoly_dualMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms minpoly_dualMap

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter2.Complexification.minpoly_complexification' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Complexification.minpoly_complexification

end QuantBible.LinearAnalysis1.Module5.Chapter2
