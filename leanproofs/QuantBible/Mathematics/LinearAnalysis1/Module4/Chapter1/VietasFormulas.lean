-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Polynomial.Vieta
import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.UniqueLinearFactorizationComplex

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Proposition: Vieta's Formulas for Complex Polynomials
# Markdown Proof: [[Proof of Vieta's Formulas for Complex Polynomials]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 4
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Polynomials are represented canonically via `Polynomial ℂ`, the unordered tuple of roots
  up to permutation is represented canonically via `p.roots : Multiset ℂ`, and the $k$-th
  elementary symmetric sum is represented canonically via `Multiset.esymm`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a product of monic linear factors `X - C r` indexed by a multiset is monic.
-/
private lemma monic_multiset_prod_X_sub_C' (s : Multiset ℂ) :
    (s.map fun r => X - C r).prod.Monic := by
  exact Polynomial.monic_multiset_prod_of_monic s (fun r => X - C r)
    (fun r _ => Polynomial.monic_X_sub_C r)

/--
Computes the degree of a product of monic linear factors `X - C r` as the cardinality
of the indexing multiset.
-/
private lemma natDegree_multiset_prod_X_sub_C' (s : Multiset ℂ) :
    (s.map fun r => X - C r).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have h_monic_a : (X - C a).Monic := Polynomial.monic_X_sub_C a
    have h_monic_s : (s.map fun r => X - C r).prod.Monic := monic_multiset_prod_X_sub_C' s
    rw [h_monic_a.natDegree_mul h_monic_s, Polynomial.natDegree_X_sub_C, ih]
    omega

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Vieta's formulas for every nonconstant complex polynomial
`p : Polynomial ℂ` (`1 ≤ p.natDegree`): the general elementary symmetric polynomial
formula `p.roots.esymm k = (-1)^k * p.coeff (m - k) / p.leadingCoeff` for all `k ≤ m`,
together with the sum-of-roots and product-of-roots specializations.
-/
theorem vietas_formulas
    (p : Polynomial ℂ)
    (h_deg : 1 ≤ p.natDegree) :
    (∀ k : ℕ, k ≤ p.natDegree →
      p.roots.esymm k =
        (-1 : ℂ) ^ k * p.coeff (p.natDegree - k) / p.leadingCoeff) ∧
    (p.roots.sum = -p.coeff (p.natDegree - 1) / p.leadingCoeff) ∧
    (p.roots.prod =
      (-1 : ℂ) ^ p.natDegree * p.coeff 0 / p.leadingCoeff) := by
  -- Milestone 1: Obtain the unique linear factorization of p over ℂ.
  obtain ⟨⟨c, roots, hc_ne, h_card, h_fac⟩, _⟩ :=
    unique_linear_factorization_complex p h_deg
  -- Milestone 2: Identify c with p.leadingCoeff and roots with p.roots.
  have h_lc : p.leadingCoeff = c := by
    have h_monic := monic_multiset_prod_X_sub_C' roots
    rw [h_fac, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      h_monic.leadingCoeff, mul_one]
  have h_roots_eq : p.roots = roots := by
    rw [h_fac, Polynomial.roots_C_mul _ hc_ne, Polynomial.roots_multiset_prod_X_sub_C]
  have h_lc_ne : p.leadingCoeff ≠ 0 := h_lc ▸ hc_ne
  -- Milestone 3: Prove the general elementary symmetric polynomial identity.
  have h_esymm : ∀ k : ℕ, k ≤ p.natDegree →
      p.roots.esymm k =
        (-1 : ℂ) ^ k * p.coeff (p.natDegree - k) / p.leadingCoeff := by
    intro k hk
    have h_coeff_fac :
        p.coeff (p.natDegree - k) =
          c * (roots.map fun r => X - C r).prod.coeff (p.natDegree - k) := by
      rw [h_fac, Polynomial.coeff_C_mul]
    have h_vieta :
        (roots.map fun r => X - C r).prod.coeff (p.natDegree - k) =
          (-1 : ℂ) ^ k * roots.esymm k := by
      have h_sub_le : p.natDegree - k ≤ roots.card := by omega
      have h_prod := Multiset.prod_X_sub_C_coeff roots h_sub_le
      have h_exp : roots.card - (p.natDegree - k) = k := by omega
      rw [h_exp] at h_prod
      exact h_prod
    have h_eq :
        p.coeff (p.natDegree - k) =
          p.leadingCoeff * ((-1 : ℂ) ^ k * p.roots.esymm k) := by
      rw [h_coeff_fac, h_vieta, h_lc, h_roots_eq]
    rw [h_eq]
    field_simp [h_lc_ne]
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  -- Milestone 4: Specialize to k = 1 (sum of roots) and k = m (product of roots).
  refine ⟨h_esymm, ?_, ?_⟩
  · have h1 := h_esymm 1 h_deg
    simpa [Multiset.esymm, Multiset.powersetCard_one] using h1
  · have hm := h_esymm p.natDegree (le_refl p.natDegree)
    have h_card_p : p.roots.card = p.natDegree := by
      rw [h_roots_eq, h_card]
    have h_esymm_top : p.roots.esymm p.natDegree = p.roots.prod := by
      rw [← h_card_p]
      simp [Multiset.esymm, Multiset.powersetCard_self]
    rw [h_esymm_top, Nat.sub_self] at hm
    exact hm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `vietas_formulas` is non-vacuous using the explicit degree-2 witness
`p(z) = 2z² - 10z + 12 = 2(z - 2)(z - 3)`, where `λ₁ + λ₂ = 5 = -(-10)/2` and
`λ₁ λ₂ = 6 = 12/2`.
-/
lemma vietas_formulas_witness :
    ∃ (p : Polynomial ℂ),
      1 ≤ p.natDegree ∧
      p.natDegree = 2 ∧
      p.leadingCoeff = 2 ∧
      p.roots.sum = 5 ∧
      p.roots.prod = 6 := by
  let p : Polynomial ℂ := C 2 * X ^ 2 - C 10 * X + C 12
  let roots : Multiset ℂ := {2, 3}
  have h_fac : p = C 2 * (roots.map fun r => X - C r).prod := by
    have h10 : (C 10 : Polynomial ℂ) = C 2 * (C 2 + C 3) := by
      rw [← map_add, ← map_mul]
      norm_num
    have h12 : (C 12 : Polynomial ℂ) = C 2 * (C 2 * C 3) := by
      rw [← map_mul, ← map_mul]
      norm_num
    change C 2 * X ^ 2 - C 10 * X + C 12 = C 2 * (({2, 3} : Multiset ℂ).map fun r => X - C r).prod
    rw [h10, h12]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton]
    ring
  have h_deg_eq : p.natDegree = 2 := by
    rw [h_fac, Polynomial.natDegree_C_mul (by norm_num : (2 : ℂ) ≠ 0),
      natDegree_multiset_prod_X_sub_C']
    simp [roots]
  have h_lc_eq : p.leadingCoeff = 2 := by
    have h_monic := monic_multiset_prod_X_sub_C' roots
    rw [h_fac, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      h_monic.leadingCoeff, mul_one]
  have h_roots_eq : p.roots = roots := by
    rw [h_fac, Polynomial.roots_C_mul _ (by norm_num : (2 : ℂ) ≠ 0),
      Polynomial.roots_multiset_prod_X_sub_C]
  refine ⟨p, by omega, h_deg_eq, h_lc_eq, ?_, ?_⟩
  · rw [h_roots_eq]
    simp [roots]
    norm_num
  · rw [h_roots_eq]
    simp [roots]
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.vietas_formulas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vietas_formulas

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.vietas_formulas_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vietas_formulas_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
