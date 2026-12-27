-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Theorem: Unique Irreducible Factorization of Polynomials over ℝ
# Markdown Proof: [[Proof of Unique Irreducible Factorization of Polynomials over R]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm. 4.14
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Polynomials are represented canonically via `Polynomial ℝ`, and the unordered tuples of
  real roots and irreducible quadratic coefficient pairs `(b, c)` up to permutation are
  represented canonically via `Multiset ℝ` and `Multiset (ℝ × ℝ)`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a monic quadratic `X^2 + C b * X + C c` over `ℝ` is monic.
-/
private lemma monic_quad (bc : ℝ × ℝ) :
    (X ^ 2 + C bc.1 * X + C bc.2 : Polynomial ℝ).Monic := by
  have h1 : (X ^ 2 : Polynomial ℝ).Monic := monic_X_pow 2
  have h2 : (C bc.1 * X + C bc.2 : Polynomial ℝ).degree < (X ^ 2 : Polynomial ℝ).degree := by
    compute_degree!
  simpa [add_assoc] using h1.add_of_left h2

/--
Computes the `natDegree` of a monic quadratic `X^2 + C b * X + C c` over `ℝ`.
-/
private lemma natDegree_quad (bc : ℝ × ℝ) :
    (X ^ 2 + C bc.1 * X + C bc.2 : Polynomial ℝ).natDegree = 2 := by
  compute_degree!

/--
Shows that a product of monic linear factors `X - C r` over `ℝ` is monic.
-/
private lemma monic_multiset_prod_linear (L : Multiset ℝ) :
    (L.map fun r => X - C r).prod.Monic :=
  Polynomial.monic_multiset_prod_of_monic L (fun r => X - C r)
    (fun r _ => Polynomial.monic_X_sub_C r)

/--
Shows that a product of monic quadratic factors over `ℝ` is monic.
-/
private lemma monic_multiset_prod_quad (Q : Multiset (ℝ × ℝ)) :
    (Q.map fun (bc : ℝ × ℝ) => X ^ 2 + C bc.1 * X + C bc.2).prod.Monic :=
  Polynomial.monic_multiset_prod_of_monic Q (fun (bc : ℝ × ℝ) => X ^ 2 + C bc.1 * X + C bc.2)
    (fun bc _ => monic_quad bc)

/--
Computes the `natDegree` of a product of monic linear factors over `ℝ`.
-/
private lemma natDegree_multiset_prod_linear (L : Multiset ℝ) :
    (L.map fun r => X - C r).prod.natDegree = L.card := by
  induction L using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [(monic_X_sub_C a).natDegree_mul (monic_multiset_prod_linear s), natDegree_X_sub_C, ih]
    omega

/--
Computes the `natDegree` of a product of monic quadratic factors over `ℝ`.
-/
private lemma natDegree_multiset_prod_quad (Q : Multiset (ℝ × ℝ)) :
    (Q.map fun (bc : ℝ × ℝ) => X ^ 2 + C bc.1 * X + C bc.2).prod.natDegree = 2 * Q.card := by
  induction Q using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [(monic_quad a).natDegree_mul (monic_multiset_prod_quad s), natDegree_quad a, ih]
    omega

/--
The upper-half-plane root `μ = -b/2 + i * √(4c - b^2)/2` associated with an irreducible
real quadratic `X^2 + bX + c` (`b^2 < 4c`).
-/
private noncomputable def upperRoot (bc : ℝ × ℝ) : ℂ :=
  ⟨-bc.1 / 2, Real.sqrt (4 * bc.2 - bc.1 ^ 2) / 2⟩

private lemma upperRoot_im_pos {bc : ℝ × ℝ} (h : bc.1 ^ 2 < 4 * bc.2) :
    0 < (upperRoot bc).im := by
  simp only [upperRoot]
  have hpos : 0 < 4 * bc.2 - bc.1 ^ 2 := by linarith
  exact div_pos (Real.sqrt_pos.mpr hpos) (by norm_num)

private lemma upperRoot_conj_im_neg {bc : ℝ × ℝ} (h : bc.1 ^ 2 < 4 * bc.2) :
    (starRingEnd ℂ (upperRoot bc)).im < 0 := by
  simp only [Complex.conj_im]
  linarith [upperRoot_im_pos h]

private lemma upperRoot_recover {bc : ℝ × ℝ} (h : bc.1 ^ 2 < 4 * bc.2) :
    (-2 * (upperRoot bc).re, Complex.normSq (upperRoot bc)) = bc := by
  have hnonneg : 0 ≤ 4 * bc.2 - bc.1 ^ 2 := by linarith
  ext
  · simp only [upperRoot]; ring
  · simp only [upperRoot, Complex.normSq_mk]
    have hsq : Real.sqrt (4 * bc.2 - bc.1 ^ 2) * Real.sqrt (4 * bc.2 - bc.1 ^ 2) =
        4 * bc.2 - bc.1 ^ 2 := Real.mul_self_sqrt hnonneg
    nlinarith

private lemma map_quad_eq_linear_pair {bc : ℝ × ℝ} (h : bc.1 ^ 2 < 4 * bc.2) :
    (X ^ 2 + C bc.1 * X + C bc.2 : Polynomial ℝ).map Complex.ofRealHom =
      (X - C (upperRoot bc)) * (X - C (starRingEnd ℂ (upperRoot bc))) := by
  have hnonneg : 0 ≤ 4 * bc.2 - bc.1 ^ 2 := by linarith
  have hsum : upperRoot bc + starRingEnd ℂ (upperRoot bc) = -(bc.1 : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.neg_re, Complex.ofReal_re, upperRoot]
      ring
    · simp only [Complex.add_im, Complex.conj_im, Complex.neg_im, Complex.ofReal_im, upperRoot]
      ring
  have hprod : upperRoot bc * starRingEnd ℂ (upperRoot bc) = (bc.2 : ℂ) := by
    rw [Complex.mul_conj, Complex.ofReal_inj]
    simp only [Complex.normSq_mk, upperRoot]
    have hsq : Real.sqrt (4 * bc.2 - bc.1 ^ 2) * Real.sqrt (4 * bc.2 - bc.1 ^ 2) =
        4 * bc.2 - bc.1 ^ 2 := Real.mul_self_sqrt hnonneg
    nlinarith
  have hmap : (X ^ 2 + C bc.1 * X + C bc.2 : Polynomial ℝ).map Complex.ofRealHom =
      X ^ 2 + C (bc.1 : ℂ) * X + C (bc.2 : ℂ) := by
    simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X]
  rw [hmap]
  calc
    X ^ 2 + C (bc.1 : ℂ) * X + C (bc.2 : ℂ)
        = X ^ 2 - C (upperRoot bc + starRingEnd ℂ (upperRoot bc)) * X +
            C (upperRoot bc * starRingEnd ℂ (upperRoot bc)) := by
              rw [hsum, hprod, map_neg]; ring
    _ = (X - C (upperRoot bc)) * (X - C (starRingEnd ℂ (upperRoot bc))) := by
              rw [map_add, map_mul]; ring

/--
Complex root multiset induced by a real factorization `(L, Q)`.
-/
private noncomputable def complexRootsOf (L : Multiset ℝ) (Q : Multiset (ℝ × ℝ)) : Multiset ℂ :=
  L.map Complex.ofReal + Q.bind (fun bc => {upperRoot bc, starRingEnd ℂ (upperRoot bc)})

private lemma map_fac_eq_complex_linear
    (c : ℝ) (L : Multiset ℝ) (Q : Multiset (ℝ × ℝ))
    (hQ : ∀ bc ∈ Q, bc.1 ^ 2 < 4 * bc.2) :
    (C c * (L.map fun r => X - C r).prod *
      (Q.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod).map Complex.ofRealHom =
    C (c : ℂ) * ((complexRootsOf L Q).map fun r => X - C r).prod := by
  have hL : ((L.map fun r => X - C r).prod).map Complex.ofRealHom =
      ((L.map Complex.ofReal).map fun r => X - C r).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    congr 1
    ext r
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hQmap :
      ((Q.map fun (bc : ℝ × ℝ) => X ^ 2 + C bc.1 * X + C bc.2).prod).map Complex.ofRealHom =
      ((Q.bind fun bc =>
        {upperRoot bc, starRingEnd ℂ (upperRoot bc)}).map fun r => X - C r).prod := by
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : a.1 ^ 2 < 4 * a.2 := hQ a (Multiset.mem_cons_self a s)
      have hs : ∀ bc ∈ s, bc.1 ^ 2 < 4 * bc.2 := fun bc hbc => hQ bc (Multiset.mem_cons_of_mem hbc)
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.cons_bind, Multiset.map_add,
        Multiset.prod_add, Function.comp_apply]
      rw [map_quad_eq_linear_pair ha, show (Multiset.map (fun x : ℝ × ℝ =>
        map Complex.ofRealHom (X ^ 2 + C x.1 * X + C x.2)) s) =
        Multiset.map (map Complex.ofRealHom ∘ fun bc : ℝ × ℝ =>
          X ^ 2 + C bc.1 * X + C bc.2) s from rfl, ih hs]
      simp [Multiset.insert_eq_cons, mul_assoc]
  rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, hL, hQmap]
  simp only [complexRootsOf, Multiset.map_add, Multiset.prod_add, mul_assoc]
  rfl

private lemma filter_im_zero_complexRootsOf
    (L : Multiset ℝ) (Q : Multiset (ℝ × ℝ))
    (hQ : ∀ bc ∈ Q, bc.1 ^ 2 < 4 * bc.2) :
    (complexRootsOf L Q).filter (fun z : ℂ => z.im = 0) = L.map Complex.ofReal := by
  simp only [complexRootsOf, Multiset.filter_add]
  have hL : (L.map Complex.ofReal).filter (fun z : ℂ => z.im = 0) = L.map Complex.ofReal := by
    rw [Multiset.filter_eq_self]
    intro z hz
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hz
    simp
  have hQ0 : (Q.bind fun bc => {upperRoot bc, starRingEnd ℂ (upperRoot bc)}).filter
      (fun z : ℂ => z.im = 0) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro z hz
    obtain ⟨bc, hbc, hmem⟩ := Multiset.mem_bind.mp hz
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact ne_of_gt (upperRoot_im_pos (hQ bc hbc))
    · exact ne_of_lt (upperRoot_conj_im_neg (hQ bc hbc))
  rw [hL, hQ0, add_zero]

private lemma filter_im_pos_complexRootsOf
    (L : Multiset ℝ) (Q : Multiset (ℝ × ℝ))
    (hQ : ∀ bc ∈ Q, bc.1 ^ 2 < 4 * bc.2) :
    (complexRootsOf L Q).filter (fun z : ℂ => 0 < z.im) = Q.map upperRoot := by
  simp only [complexRootsOf, Multiset.filter_add]
  have hL : (L.map Complex.ofReal).filter (fun z : ℂ => 0 < z.im) = 0 := by
    rw [Multiset.filter_eq_nil]
    intro z hz
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hz
    simp
  have hQp : (Q.bind fun bc => {upperRoot bc, starRingEnd ℂ (upperRoot bc)}).filter
      (fun z : ℂ => 0 < z.im) = Q.map upperRoot := by
    induction Q using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      have ha : a.1 ^ 2 < 4 * a.2 := hQ a (Multiset.mem_cons_self a s)
      have hs : ∀ bc ∈ s, bc.1 ^ 2 < 4 * bc.2 := fun bc hbc => hQ bc (Multiset.mem_cons_of_mem hbc)
      rw [Multiset.cons_bind, Multiset.filter_add, Multiset.map_cons, ih hs]
      have hpair : ({upperRoot a, starRingEnd ℂ (upperRoot a)} : Multiset ℂ).filter
          (fun z : ℂ => 0 < z.im) = {upperRoot a} := by
        rw [Multiset.insert_eq_cons,
          Multiset.filter_cons_of_pos (p := fun z : ℂ => 0 < z.im) _ (upperRoot_im_pos ha),
          show ({starRingEnd ℂ (upperRoot a)} : Multiset ℂ) =
            starRingEnd ℂ (upperRoot a) ::ₘ 0 from rfl,
          Multiset.filter_cons_of_neg (p := fun z : ℂ => 0 < z.im) _
            (not_lt.mpr (le_of_lt (upperRoot_conj_im_neg ha))),
          Multiset.filter_zero]
        rfl
      rw [hpair, Multiset.singleton_add]
  rw [hL, hQp, zero_add]

/--
Existence of real irreducible factorization by strong induction on degree.
-/
private lemma exists_irreducible_factorization_real :
    ∀ (n : ℕ), 1 ≤ n → ∀ (p : Polynomial ℝ), p.natDegree = n →
      ∃ (c : ℝ) (L : Multiset ℝ) (Q : Multiset (ℝ × ℝ)),
        c ≠ 0 ∧
        (∀ bc ∈ Q, bc.1 ^ 2 < 4 * bc.2) ∧
        L.card + 2 * Q.card = n ∧
        p = C c * (L.map fun r => X - C r).prod *
          (Q.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn p hp
    by_cases h1 : n = 1
    · subst h1
      have h_p_ne : p ≠ 0 := by intro h0; simp [h0] at hp
      have hc_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_p_ne
      refine ⟨p.leadingCoeff, {-p.coeff 0 / p.leadingCoeff}, 0, hc_ne, by simp, by simp, ?_⟩
      ext k
      rcases k with _ | _ | k
      · simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_zero,
          Multiset.prod_zero, mul_one, mul_sub, coeff_sub, coeff_C_mul, coeff_X_zero,
          mul_zero, coeff_C_zero, zero_sub]
        field_simp [hc_ne]
      · simp only [zero_add, Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_zero,
          Multiset.prod_zero, mul_one, coeff_C_mul, coeff_sub, coeff_X_one, coeff_C_succ,
          sub_zero, mul_one]
        simp only [Polynomial.leadingCoeff, hp]
      · simp only [Multiset.map_singleton, Multiset.prod_singleton, Multiset.map_zero,
          Multiset.prod_zero, mul_one, mul_sub, coeff_sub, coeff_C_mul, coeff_X, coeff_C_succ]
        have hne : 1 ≠ k + 2 := by omega
        simp only [hne, ite_false, mul_zero, sub_zero]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    · have hn2 : 2 ≤ n := by omega
      let pC : Polynomial ℂ := p.map Complex.ofRealHom
      have hpC_deg_nat : pC.natDegree = n := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hp]
      have h_p_ne : p ≠ 0 := by intro h0; simp [h0] at hp; omega
      have hpC_ne : pC ≠ 0 := by
        intro h0
        simp [h0] at hpC_deg_nat
        omega
      have hpC_deg_ne : pC.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hpC_ne, hpC_deg_nat]
        norm_cast
        omega
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root pC hpC_deg_ne
      by_cases hzim : z.im = 0
      · -- Subcase A: z is real.
        let r : ℝ := z.re
        have hr_eq : (r : ℂ) = z := by
          apply Complex.ext
          · simp [r]
          · simp [hzim]
        have hr_root : p.IsRoot r := by
          rw [Polynomial.IsRoot]
          have h := hz
          rw [Polynomial.IsRoot, Polynomial.eval_map, ← hr_eq,
            show (r : ℂ) = Complex.ofRealHom r from rfl, Polynomial.eval₂_at_apply] at h
          exact Complex.ofReal_injective (by simpa using h)
        obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_root
        have hq_ne : q ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hq; exact h_p_ne hq
        have hq_deg : q.natDegree = n - 1 := by
          have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) hq_ne
          rw [← hq, hp, Polynomial.natDegree_X_sub_C] at hmul
          omega
        obtain ⟨c, L, Q, hc_ne, hQ, hcard, hq_fac⟩ :=
          ih (n - 1) (by omega) (by omega) q hq_deg
        refine ⟨c, r ::ₘ L, Q, hc_ne, hQ, by simp; omega, ?_⟩
        calc
          p = (X - C r) * q := hq
          _ = (X - C r) * (C c * (L.map fun t => X - C t).prod *
                (Q.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod) := by rw [hq_fac]
          _ = C c * (((r ::ₘ L).map fun t => X - C t).prod) *
                (Q.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod := by
                simp only [Multiset.map_cons, Multiset.prod_cons]; ring
      · -- Subcase B: z is nonreal.
        let bc : ℝ × ℝ := (-2 * z.re, Complex.normSq z)
        have hbc : bc.1 ^ 2 < 4 * bc.2 := by
          simp only [bc, Complex.normSq_apply]
          have hpos : 0 < z.im ^ 2 := sq_pos_of_ne_zero hzim
          nlinarith
        let f : Polynomial ℝ := X ^ 2 + C bc.1 * X + C bc.2
        have hf_monic : f.Monic := monic_quad bc
        have hf_deg : f.natDegree = 2 := natDegree_quad bc
        have hfC_eq : f.map Complex.ofRealHom = (X - C z) * (X - C (starRingEnd ℂ z)) := by
          have hsum : z + starRingEnd ℂ z = -(bc.1 : ℂ) := by
            apply Complex.ext
            · simp [bc]; ring
            · simp [bc]
          have hprod : z * starRingEnd ℂ z = (bc.2 : ℂ) := by
            rw [Complex.mul_conj]
          simp only [f, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
            Polynomial.map_C, Polynomial.map_X]
          calc
            X ^ 2 + C (bc.1 : ℂ) * X + C (bc.2 : ℂ)
                = X ^ 2 - C (z + starRingEnd ℂ z) * X + C (z * starRingEnd ℂ z) := by
                    rw [hsum, hprod, map_neg]; ring
            _ = (X - C z) * (X - C (starRingEnd ℂ z)) := by
                    rw [map_add, map_mul]; ring
        have hz_conj_root : pC.IsRoot (starRingEnd ℂ z) := by
          rw [Polynomial.IsRoot]
          have h := congr_arg (starRingEnd ℂ) hz
          simp only [map_zero, pC, Polynomial.eval_map] at h ⊢
          rw [Polynomial.hom_eval₂] at h
          have hcomp : (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom := by
            ext x; simp
          rw [hcomp] at h
          exact h
        have hfC_dvd : f.map Complex.ofRealHom ∣ pC := by
          rw [hfC_eq]
          obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hz
          have hh_root : h.IsRoot (starRingEnd ℂ z) := by
            have h_eval := hz_conj_root
            rw [Polynomial.IsRoot, hh, Polynomial.eval_mul, Polynomial.eval_sub,
              Polynomial.eval_X, Polynomial.eval_C] at h_eval
            have hne : starRingEnd ℂ z - z ≠ 0 := by
              intro h0
              have him := congr_arg Complex.im h0
              simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at him
              exact hzim (by linarith)
            exact (mul_eq_zero.mp h_eval).resolve_left hne
          obtain ⟨qC, hqC⟩ := Polynomial.dvd_iff_isRoot.mpr hh_root
          refine ⟨qC, ?_⟩
          rw [hh, hqC]; ring
        have hf_dvd : f ∣ p := by
          have hmod_zero_C : (p %ₘ f).map Complex.ofRealHom = 0 := by
            rw [Polynomial.map_modByMonic _ hf_monic]
            exact (Polynomial.modByMonic_eq_zero_iff_dvd
              (hf_monic.map Complex.ofRealHom)).mpr hfC_dvd
          have hmod_zero : p %ₘ f = 0 :=
            Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
              (by simpa using hmod_zero_C)
          exact (Polynomial.modByMonic_eq_zero_iff_dvd hf_monic).mp hmod_zero
        obtain ⟨q, hq⟩ := hf_dvd
        have hq_ne : q ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hq; exact h_p_ne hq
        have hq_deg : q.natDegree = n - 2 := by
          have hmul := hf_monic.natDegree_mul' hq_ne
          rw [← hq, hp, hf_deg] at hmul
          omega
        by_cases h2 : n = 2
        · subst h2
          have hq_const : q = C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
          have hq_lc : q.leadingCoeff = q.coeff 0 := by
            rw [Polynomial.leadingCoeff, hq_deg]
          have hc_ne : q.coeff 0 ≠ 0 := by
            rw [← hq_lc]; exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
          refine ⟨q.coeff 0, 0, {bc}, hc_ne, ?_, by simp, ?_⟩
          · intro x hx
            simp only [Multiset.mem_singleton] at hx
            rwa [hx]
          · simp only [Multiset.map_zero, Multiset.prod_zero, mul_one,
              Multiset.map_singleton, Multiset.prod_singleton]
            rw [hq, hq_const, mul_comm]
            simp [f]
        · obtain ⟨c, L, Q, hc_ne, hQ, hcard, hq_fac⟩ :=
            ih (n - 2) (by omega) (by omega) q hq_deg
          refine ⟨c, L, bc ::ₘ Q, hc_ne, ?_, by simp; omega, ?_⟩
          · intro x hx
            rcases Multiset.mem_cons.mp hx with rfl | hmem
            · exact hbc
            · exact hQ x hmem
          · calc
              p = f * q := hq
              _ = f * (C c * (L.map fun t => X - C t).prod *
                    (Q.map fun bc' => X ^ 2 + C bc'.1 * X + C bc'.2).prod) := by rw [hq_fac]
              _ = C c * (L.map fun t => X - C t).prod *
                    ((bc ::ₘ Q).map fun bc' => X ^ 2 + C bc'.1 * X + C bc'.2).prod := by
                    simp only [Multiset.map_cons, Multiset.prod_cons, f]; ring

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that every nonconstant polynomial `p : Polynomial ℝ` (`1 ≤ p.natDegree`)
admits a factorization as a nonzero real scalar times a product of monic linear factors
and monic irreducible quadratic factors (`b^2 < 4c`), and that the leading scalar and
both multisets of factors are uniquely determined.
-/
theorem unique_irreducible_factorization_real
    (p : Polynomial ℝ)
    (h_deg : 1 ≤ p.natDegree) :
    (∃ (c : ℝ) (L : Multiset ℝ) (Q : Multiset (ℝ × ℝ)),
      c ≠ 0 ∧
      (∀ bc ∈ Q, bc.1 ^ 2 < 4 * bc.2) ∧
      L.card + 2 * Q.card = p.natDegree ∧
      p = C c * (L.map fun r => X - C r).prod *
        (Q.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod) ∧
    (∀ (c₁ c₂ : ℝ) (L₁ L₂ : Multiset ℝ) (Q₁ Q₂ : Multiset (ℝ × ℝ)),
      c₁ ≠ 0 →
      c₂ ≠ 0 →
      (∀ bc ∈ Q₁, bc.1 ^ 2 < 4 * bc.2) →
      (∀ bc ∈ Q₂, bc.1 ^ 2 < 4 * bc.2) →
      p = C c₁ * (L₁.map fun r => X - C r).prod *
        (Q₁.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod →
      p = C c₂ * (L₂.map fun r => X - C r).prod *
        (Q₂.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod →
      c₁ = c₂ ∧ L₁ = L₂ ∧ Q₁ = Q₂) := by
  constructor
  · exact exists_irreducible_factorization_real p.natDegree h_deg p rfl
  · intro c₁ c₂ L₁ L₂ Q₁ Q₂ hc₁ hc₂ hQ₁ hQ₂ hp₁ hp₂
    -- Step 1: Leading constants agree.
    have h_lc₁ : p.leadingCoeff = c₁ := by
      rw [hp₁, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, (monic_multiset_prod_linear L₁).leadingCoeff,
        (monic_multiset_prod_quad Q₁).leadingCoeff, mul_one, mul_one]
    have h_lc₂ : p.leadingCoeff = c₂ := by
      rw [hp₂, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_C, (monic_multiset_prod_linear L₂).leadingCoeff,
        (monic_multiset_prod_quad Q₂).leadingCoeff, mul_one, mul_one]
    have h_c_eq : c₁ = c₂ := h_lc₁.symm.trans h_lc₂
    -- Step 2: Complex root multisets agree.
    have hmap₁ : p.map Complex.ofRealHom =
        C (c₁ : ℂ) * ((complexRootsOf L₁ Q₁).map fun r => X - C r).prod := by
      rw [hp₁]; exact map_fac_eq_complex_linear c₁ L₁ Q₁ hQ₁
    have hmap₂ : p.map Complex.ofRealHom =
        C (c₂ : ℂ) * ((complexRootsOf L₂ Q₂).map fun r => X - C r).prod := by
      rw [hp₂]; exact map_fac_eq_complex_linear c₂ L₂ Q₂ hQ₂
    have h_roots_eq : complexRootsOf L₁ Q₁ = complexRootsOf L₂ Q₂ := by
      have hr₁ : (p.map Complex.ofRealHom).roots = complexRootsOf L₁ Q₁ := by
        rw [hmap₁, Polynomial.roots_C_mul _ (Complex.ofReal_ne_zero.mpr hc₁),
          Polynomial.roots_multiset_prod_X_sub_C]
      have hr₂ : (p.map Complex.ofRealHom).roots = complexRootsOf L₂ Q₂ := by
        rw [hmap₂, Polynomial.roots_C_mul _ (Complex.ofReal_ne_zero.mpr hc₂),
          Polynomial.roots_multiset_prod_X_sub_C]
      exact hr₁.symm.trans hr₂
    -- Step 3: Filter by imaginary part to recover L and Q.
    have h_L_eq : L₁ = L₂ := by
      have hf := congr_arg (Multiset.filter (fun z : ℂ => z.im = 0)) h_roots_eq
      rw [filter_im_zero_complexRootsOf L₁ Q₁ hQ₁,
        filter_im_zero_complexRootsOf L₂ Q₂ hQ₂] at hf
      exact Multiset.map_injective Complex.ofReal_injective hf
    have h_Q_eq : Q₁ = Q₂ := by
      have hf := congr_arg (Multiset.filter (fun z : ℂ => 0 < z.im)) h_roots_eq
      rw [filter_im_pos_complexRootsOf L₁ Q₁ hQ₁,
        filter_im_pos_complexRootsOf L₂ Q₂ hQ₂] at hf
      have hrec := congr_arg (Multiset.map (fun μ : ℂ => (-2 * μ.re, Complex.normSq μ))) hf
      simp only [Multiset.map_map, Function.comp_def] at hrec
      have h1 : Q₁.map (fun bc => (-2 * (upperRoot bc).re, Complex.normSq (upperRoot bc))) =
          Q₁ := by
        conv_rhs => rw [← Multiset.map_id Q₁]
        exact Multiset.map_congr rfl fun bc hbc => upperRoot_recover (hQ₁ bc hbc)
      have h2 : Q₂.map (fun bc => (-2 * (upperRoot bc).re, Complex.normSq (upperRoot bc))) =
          Q₂ := by
        conv_rhs => rw [← Multiset.map_id Q₂]
        exact Multiset.map_congr rfl fun bc hbc => upperRoot_recover (hQ₂ bc hbc)
      rw [h1, h2] at hrec
      exact hrec
    exact ⟨h_c_eq, h_L_eq, h_Q_eq⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `unique_irreducible_factorization_real` is non-vacuous using the
explicit degree-3 witness `p(x) = 2(x - 1)(x^2 + 2x + 5)`.
-/
lemma unique_irreducible_factorization_real_witness :
    ∃ (p : Polynomial ℝ) (c : ℝ) (L : Multiset ℝ) (Q : Multiset (ℝ × ℝ)),
      1 ≤ p.natDegree ∧
      p.natDegree = 3 ∧
      c ≠ 0 ∧
      (∀ bc ∈ Q, bc.1 ^ 2 < 4 * bc.2) ∧
      L.card + 2 * Q.card = p.natDegree ∧
      p = C c * (L.map fun r => X - C r).prod *
        (Q.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod := by
  let L : Multiset ℝ := {1}
  let Q : Multiset (ℝ × ℝ) := {(2, 5)}
  let p : Polynomial ℝ := C 2 * (X - C 1) * (X ^ 2 + C 2 * X + C 5)
  have h_fac : p = C 2 * (L.map fun r => X - C r).prod *
      (Q.map fun bc => X ^ 2 + C bc.1 * X + C bc.2).prod := by
    simp [p, L, Q]
  have h_deg_eq : p.natDegree = 3 := by
    rw [h_fac, mul_assoc, Polynomial.natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0),
      (monic_multiset_prod_linear L).natDegree_mul (monic_multiset_prod_quad Q),
      natDegree_multiset_prod_linear, natDegree_multiset_prod_quad]
    simp [L, Q]
  have hQ : ∀ bc ∈ Q, bc.1 ^ 2 < 4 * bc.2 := by
    intro bc hbc
    simp only [Q, Multiset.mem_singleton] at hbc
    subst hbc
    norm_num
  refine ⟨p, 2, L, Q, by omega, h_deg_eq, by norm_num, hQ, ?_, h_fac⟩
  rw [h_deg_eq]
  simp [L, Q]

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.unique_irreducible_factorization_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_irreducible_factorization_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.unique_irreducible_factorization_real_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_irreducible_factorization_real_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
