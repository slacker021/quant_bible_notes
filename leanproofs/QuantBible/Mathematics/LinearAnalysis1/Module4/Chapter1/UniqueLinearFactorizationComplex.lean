-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Roots

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Theorem: Unique Linear Factorization of Complex Polynomials
# Markdown Proof: [[Proof of Unique Linear Factorization of Complex Polynomials]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm. 4.13
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Polynomials are represented canonically via `Polynomial ℂ`, and the unordered tuple of roots
  up to permutation is represented canonically via `Multiset ℂ`.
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
private lemma monic_multiset_prod_X_sub_C (s : Multiset ℂ) :
    (s.map fun r => X - C r).prod.Monic := by
  exact Polynomial.monic_multiset_prod_of_monic s (fun r => X - C r)
    (fun r _ => Polynomial.monic_X_sub_C r)

/--
Computes the degree of a product of monic linear factors `X - C r` as the cardinality
of the indexing multiset.
-/
private lemma natDegree_multiset_prod_X_sub_C (s : Multiset ℂ) :
    (s.map fun r => X - C r).prod.natDegree = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    have h_monic_a : (X - C a).Monic := Polynomial.monic_X_sub_C a
    have h_monic_s : (s.map fun r => X - C r).prod.Monic := monic_multiset_prod_X_sub_C s
    rw [h_monic_a.natDegree_mul h_monic_s, Polynomial.natDegree_X_sub_C, ih]
    omega

/--
Constructs a linear factorization over `ℂ` for every nonconstant polynomial by induction
on its degree, invoking the Fundamental Theorem of Algebra at each inductive step.
-/
private lemma exists_linear_factorization_complex :
    ∀ (m : ℕ), 1 ≤ m → ∀ (p : Polynomial ℂ), p.natDegree = m →
      ∃ (c : ℂ) (roots : Multiset ℂ),
        c ≠ 0 ∧
        roots.card = m ∧
        p = C c * (roots.map fun r => X - C r).prod
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, p, hp => by
    have h_ne_zero : p ≠ 0 := by
      intro h0
      simp [h0] at hp
    have h_c_ne : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_ne_zero
    let a₀ : ℂ := p.coeff 0
    let c : ℂ := p.leadingCoeff
    let r₁ : ℂ := -a₀ / c
    refine ⟨c, {r₁}, h_c_ne, by simp, ?_⟩
    ext n
    rcases n with _ | _ | n
    · simp only [Multiset.map_singleton, Multiset.prod_singleton, mul_sub, coeff_sub,
        coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_sub]
      change p.coeff 0 = -(c * r₁)
      have hc : c ≠ 0 := h_c_ne
      simp only [r₁]
      field_simp [hc]
      ring
    · simp only [zero_add, Multiset.map_singleton, Multiset.prod_singleton, coeff_C_mul,
        AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply, coeff_X_one, coeff_C_succ,
        sub_zero, mul_one]
      change p.coeff 1 = p.leadingCoeff
      simp only [Polynomial.leadingCoeff, hp]
    · simp only [Multiset.map_singleton, Multiset.prod_singleton, mul_sub, coeff_sub,
        coeff_C_mul, coeff_X, coeff_C_succ]
      have h_ne1 : 1 ≠ n + 2 := by omega
      simp only [h_ne1, ite_false, mul_zero, sub_zero]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  | m + 2, _, p, hp => by
    -- Milestone 1: Apply the Fundamental Theorem of Algebra to obtain a root of p.
    have h_deg_ne : p.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hp), hp]
      norm_cast
    obtain ⟨r₁, hr₁⟩ := IsAlgClosed.exists_root p h_deg_ne
    -- Milestone 2: Factor out (X - C r₁) using the Factor Theorem.
    have h_dvd : (X - C r₁) ∣ p := Polynomial.dvd_iff_isRoot.mpr hr₁
    obtain ⟨q, hq⟩ := h_dvd
    have h_p_ne : p ≠ 0 := by
      intro h0
      simp [h0] at hp
    have h_q_ne : q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hq
      exact h_p_ne hq
    have h_q_deg : q.natDegree = m + 1 := by
      have h_mul_deg : ((X - C r₁) * q).natDegree = (X - C r₁).natDegree + q.natDegree :=
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r₁) h_q_ne
      rw [← hq, hp, Polynomial.natDegree_X_sub_C] at h_mul_deg
      omega
    -- Milestone 3: Apply the induction hypothesis to q and prepend r₁.
    obtain ⟨c, roots, hc_ne, h_card, h_q_fac⟩ :=
      exists_linear_factorization_complex (m + 1) (by omega) q h_q_deg
    refine ⟨c, r₁ ::ₘ roots, hc_ne, by simp [h_card], ?_⟩
    calc
      p = (X - C r₁) * q := hq
      _ = (X - C r₁) * (C c * (roots.map fun r => X - C r).prod) := by rw [h_q_fac]
      _ = C c * ((X - C r₁) * (roots.map fun r => X - C r).prod) := by ring
      _ = C c * ((r₁ ::ₘ roots).map fun r => X - C r).prod := by
            simp only [Multiset.map_cons, Multiset.prod_cons]

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that every nonconstant polynomial `p : Polynomial ℂ` (`1 ≤ p.natDegree`)
admits a factorization as a nonzero scalar times a product of monic linear factors,
and that both the leading scalar and the multiset of roots are uniquely determined.
-/
theorem unique_linear_factorization_complex
    (p : Polynomial ℂ)
    (h_deg : 1 ≤ p.natDegree) :
    (∃ (c : ℂ) (roots : Multiset ℂ),
      c ≠ 0 ∧
      roots.card = p.natDegree ∧
      p = C c * (roots.map fun r => X - C r).prod) ∧
    (∀ (c₁ c₂ : ℂ) (r₁ r₂ : Multiset ℂ),
      c₁ ≠ 0 →
      c₂ ≠ 0 →
      p = C c₁ * (r₁.map fun r => X - C r).prod →
      p = C c₂ * (r₂.map fun r => X - C r).prod →
      c₁ = c₂ ∧ r₁ = r₂) := by
  constructor
  · -- Existence follows directly by induction on p.natDegree.
    exact exists_linear_factorization_complex p.natDegree h_deg p rfl
  · -- Uniqueness of leading scalar and multiset of roots.
    intro c₁ c₂ r₁ r₂ hc₁ hc₂ hp₁ hp₂
    -- Milestone 1: Recover the leading scalar by comparing leading coefficients.
    have h_lc₁ : p.leadingCoeff = c₁ := by
      have h_monic₁ := monic_multiset_prod_X_sub_C r₁
      rw [hp₁, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        h_monic₁.leadingCoeff, mul_one]
    have h_lc₂ : p.leadingCoeff = c₂ := by
      have h_monic₂ := monic_multiset_prod_X_sub_C r₂
      rw [hp₂, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        h_monic₂.leadingCoeff, mul_one]
    have h_c_eq : c₁ = c₂ := by
      calc
        c₁ = p.leadingCoeff := h_lc₁.symm
        _ = c₂ := h_lc₂
    -- Milestone 2: Recover the multiset of roots using `Polynomial.roots`.
    have h_r₁_eq : p.roots = r₁ := by
      rw [hp₁, Polynomial.roots_C_mul _ hc₁, Polynomial.roots_multiset_prod_X_sub_C]
    have h_r₂_eq : p.roots = r₂ := by
      rw [hp₂, Polynomial.roots_C_mul _ hc₂, Polynomial.roots_multiset_prod_X_sub_C]
    have h_r_eq : r₁ = r₂ := by
      calc
        r₁ = p.roots := h_r₁_eq.symm
        _ = r₂ := h_r₂_eq
    exact ⟨h_c_eq, h_r_eq⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `unique_linear_factorization_complex` is non-vacuous using the
explicit degree-2 witness `p(z) = 3z² + 3 = 3(z - i)(z + i)`.
-/
lemma unique_linear_factorization_complex_witness :
    ∃ (p : Polynomial ℂ) (c : ℂ) (roots : Multiset ℂ),
      1 ≤ p.natDegree ∧
      p.natDegree = 2 ∧
      c ≠ 0 ∧
      roots.card = p.natDegree ∧
      p = C c * (roots.map fun r => X - C r).prod := by
  let p : Polynomial ℂ := C 3 * X ^ 2 + C 3
  let roots : Multiset ℂ := {Complex.I, -Complex.I}
  have h_prod : (roots.map fun r => X - C r).prod = (X - C Complex.I) * (X + C Complex.I) := by
    simp [roots, map_neg]
  have h_fac : p = C 3 * (roots.map fun r => X - C r).prod := by
    rw [h_prod]
    have h_I_sq : (C Complex.I : Polynomial ℂ) * C Complex.I = -1 := by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
    calc
      C 3 * X ^ 2 + C 3 = C 3 * (X ^ 2 + 1) := by ring
      _ = C 3 * (X ^ 2 - C Complex.I * C Complex.I) := by rw [h_I_sq]; ring
      _ = C 3 * ((X - C Complex.I) * (X + C Complex.I)) := by ring
  have h_deg_eq : p.natDegree = 2 := by
    rw [h_fac, Polynomial.natDegree_C_mul (by norm_num : (3 : ℂ) ≠ 0),
      natDegree_multiset_prod_X_sub_C]
    simp [roots]
  refine ⟨p, 3, roots, by omega, h_deg_eq, by norm_num, ?_, h_fac⟩
  rw [h_deg_eq]
  simp [roots]

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.unique_linear_factorization_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_linear_factorization_complex

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.unique_linear_factorization_complex_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unique_linear_factorization_complex_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
