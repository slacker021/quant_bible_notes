-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 4 - Polynomials, Chapter 1
# Target: Theorem: Bézout's Identity for Coprime Complex Polynomials
# Markdown Proof: [[Proof of Bezout's Identity for Coprime Complex Polynomials]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Polynomials are represented canonically via `Polynomial ℂ`.
  The coprimality condition "no zeros in common in `ℂ`" is stated directly as
  `∀ z : ℂ, ¬(p.eval z = 0 ∧ q.eval z = 0)`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that two nonconstant complex polynomials with no common root in `ℂ` are coprime
in the Euclidean domain `Polynomial ℂ`.
-/
private lemma isCoprime_of_no_common_root
    (p q : Polynomial ℂ)
    (hm : 1 ≤ p.natDegree)
    (h_coprime : ∀ z : ℂ, ¬(p.eval z = 0 ∧ q.eval z = 0)) :
    IsCoprime p q := by
  let g : Polynomial ℂ := EuclideanDomain.gcd p q
  have hp_ne : p ≠ 0 := by
    intro h0
    simp [h0] at hm
  have hg_dvd_p : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hg_dvd_q : g ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hg_ne : g ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hg_dvd_p
    exact hp_ne hg_dvd_p
  have hg_deg_zero : g.natDegree = 0 := by
    by_contra h_ne
    have h_deg_ne : g.degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree hg_ne]
      norm_cast
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root g h_deg_ne
    have hz_eval : g.eval z = 0 := hz
    have hpz : p.eval z = 0 := by
      obtain ⟨k, hk⟩ := hg_dvd_p
      rw [hk, Polynomial.eval_mul, hz_eval, zero_mul]
    have hqz : q.eval z = 0 := by
      obtain ⟨k, hk⟩ := hg_dvd_q
      rw [hk, Polynomial.eval_mul, hz_eval, zero_mul]
    exact h_coprime z ⟨hpz, hqz⟩
  have hg_unit : IsUnit g := by
    rw [Polynomial.isUnit_iff]
    refine ⟨g.coeff 0, ?_, Polynomial.eq_C_of_natDegree_eq_zero hg_deg_zero |>.symm⟩
    have hc : g.coeff 0 ≠ 0 := by
      intro h0
      have hg0 : g = 0 := by
        rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg_zero, h0, map_zero]
      exact hg_ne hg0
    exact hc.isUnit
  have h_gcd_bezout : g = p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q :=
    EuclideanDomain.gcd_eq_gcd_ab p q
  obtain ⟨u, hu⟩ := hg_unit
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA p q, ↑u⁻¹ * EuclideanDomain.gcdB p q, ?_⟩
  calc
    ↑u⁻¹ * EuclideanDomain.gcdA p q * p + ↑u⁻¹ * EuclideanDomain.gcdB p q * q
        = ↑u⁻¹ * (p * EuclideanDomain.gcdA p q + q * EuclideanDomain.gcdB p q) := by ring
    _ = ↑u⁻¹ * g := by rw [← h_gcd_bezout]
    _ = ↑u⁻¹ * ↑u := by rw [← hu]
    _ = 1 := by simp

-- Zone 5: Primary Target Theorem
/--
Bézout's identity for coprime complex polynomials: if `p, q : Polynomial ℂ` have degrees
`m := p.natDegree ≥ 1` and `n := q.natDegree ≥ 1` and share no common root in `ℂ`, then
there exists a unique pair `(r, s)` with `r.natDegree ≤ n - 1`, `s.natDegree ≤ m - 1`,
and `r * p + s * q = 1`.
-/
theorem bezout_identity_complex
    (p q : Polynomial ℂ)
    (hm : 1 ≤ p.natDegree)
    (hn : 1 ≤ q.natDegree)
    (h_coprime : ∀ z : ℂ, ¬(p.eval z = 0 ∧ q.eval z = 0)) :
    ∃! rs : Polynomial ℂ × Polynomial ℂ,
      rs.1.natDegree ≤ q.natDegree - 1 ∧
      rs.2.natDegree ≤ p.natDegree - 1 ∧
      rs.1 * p + rs.2 * q = 1 := by
  have hp_ne : p ≠ 0 := by intro h0; simp [h0] at hm
  have hq_ne : q ≠ 0 := by intro h0; simp [h0] at hn
  have h_cop : IsCoprime p q := isCoprime_of_no_common_root p q hm h_coprime
  -- Existence
  obtain ⟨r₀, s₀, h_eq₀⟩ := h_cop
  let k : Polynomial ℂ := r₀ / q
  let r : Polynomial ℂ := r₀ % q
  let s : Polynomial ℂ := s₀ + k * p
  have h_div : q * k + r = r₀ := EuclideanDomain.div_add_mod r₀ q
  have h_bez : r * p + s * q = 1 := by
    calc
      r * p + s * q = r * p + (s₀ + k * p) * q := rfl
      _ = (q * k + r) * p + s₀ * q := by ring
      _ = r₀ * p + s₀ * q := by rw [h_div]
      _ = 1 := h_eq₀
  have hr_deg : r.natDegree ≤ q.natDegree - 1 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hlt : r.degree < q.degree := EuclideanDomain.mod_lt r₀ hq_ne
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hq_ne] at hlt
      have hlt_nat : r.natDegree < q.natDegree := by exact_mod_cast hlt
      omega
  have hs_deg : s.natDegree ≤ p.natDegree - 1 := by
    by_cases hs0 : s = 0
    · simp [hs0]
    · by_contra h_gt
      have h_ge : p.natDegree ≤ s.natDegree := by omega
      have h_sq_deg : (s * q).natDegree = s.natDegree + q.natDegree :=
        Polynomial.natDegree_mul hs0 hq_ne
      have h_sq_eq : s * q = 1 - r * p := by
        linear_combination h_bez
      have h_rp_deg : (r * p).natDegree ≤ (q.natDegree - 1) + p.natDegree := by
        calc
          (r * p).natDegree ≤ r.natDegree + p.natDegree := Polynomial.natDegree_mul_le
          _ ≤ (q.natDegree - 1) + p.natDegree := by omega
      have h_rhs_deg : (1 - r * p).natDegree ≤ max (1 : Polynomial ℂ).natDegree (r * p).natDegree :=
        Polynomial.natDegree_sub_le 1 (r * p)
      rw [Polynomial.natDegree_one] at h_rhs_deg
      rw [h_sq_eq] at h_sq_deg
      omega
  refine ⟨(r, s), ⟨hr_deg, hs_deg, h_bez⟩, ?_⟩
  -- Uniqueness
  rintro ⟨r', s'⟩ ⟨hr'_deg, _, h_bez'⟩
  have h_diff : (r' - r) * p + (s' - s) * q = 0 := by
    linear_combination h_bez' - h_bez
  have h_q_dvd_rp : q ∣ (r' - r) * p := by
    refine ⟨-(s' - s), ?_⟩
    linear_combination h_diff
  have h_q_dvd_r : q ∣ (r' - r) := by
    refine ⟨s₀ * (r' - r) - r₀ * (s' - s), ?_⟩
    linear_combination r₀ * h_diff - (r' - r) * h_eq₀
  have hr_eq : r' = r := by
    by_contra h_ne
    dsimp only at hr'_deg
    have h_sub_ne : r' - r ≠ 0 := sub_ne_zero.mpr h_ne
    have h_le : q.natDegree ≤ (r' - r).natDegree := Polynomial.natDegree_le_of_dvd h_q_dvd_r h_sub_ne
    have h_sub_le : (r' - r).natDegree ≤ max r'.natDegree r.natDegree :=
      Polynomial.natDegree_sub_le r' r
    omega
  have hs_eq : s' = s := by
    rw [hr_eq, sub_self, zero_mul, zero_add] at h_diff
    have h_sub_zero : s' - s = 0 := (mul_eq_zero.mp h_diff).resolve_right hq_ne
    exact sub_eq_zero.mp h_sub_zero
  exact Prod.ext hr_eq hs_eq

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that `bezout_identity_complex` is non-vacuous using the explicit witness
`p(z) = z² + 1`, `q(z) = z - 2`, with Bézout multipliers `r(z) = 1/5` and
`s(z) = -(1/5)z - 2/5`.
-/
lemma bezout_identity_complex_witness :
    let p : Polynomial ℂ := X ^ 2 + 1
    let q : Polynomial ℂ := X - C 2
    let r : Polynomial ℂ := C (1 / 5 : ℂ)
    let s : Polynomial ℂ := C (-1 / 5 : ℂ) * X - C (2 / 5 : ℂ)
    1 ≤ p.natDegree ∧
    1 ≤ q.natDegree ∧
    (∀ z : ℂ, ¬(p.eval z = 0 ∧ q.eval z = 0)) ∧
    r.natDegree ≤ q.natDegree - 1 ∧
    s.natDegree ≤ p.natDegree - 1 ∧
    r * p + s * q = 1 := by
  intro p q r s
  have hp_deg : p.natDegree = 2 := by
    change (X ^ 2 + (1 : Polynomial ℂ)).natDegree = 2
    compute_degree!
  have hq_deg : q.natDegree = 1 := by
    change (X - C (2 : ℂ)).natDegree = 1
    compute_degree!
  have hr_deg : r.natDegree ≤ 0 := by
    change (C (1 / 5 : ℂ)).natDegree ≤ 0
    simp
  have hs_deg : s.natDegree ≤ 1 := by
    change (C (-1 / 5 : ℂ) * X - C (2 / 5 : ℂ)).natDegree ≤ 1
    compute_degree!
  have h_coprime : ∀ z : ℂ, ¬(p.eval z = 0 ∧ q.eval z = 0) := by
    intro z ⟨hpz, hqz⟩
    simp only [p, q, eval_add, eval_pow, eval_X, eval_one, eval_sub, eval_C] at hpz hqz
    have hz : z = 2 := sub_eq_zero.mp hqz
    rw [hz] at hpz
    norm_num at hpz
  have h_bez : r * p + s * q = 1 := by
    dsimp [p, q, r, s]
    have h5 : (C (1 / 5 : ℂ) : Polynomial ℂ) * C 5 = 1 := by
      rw [← map_mul]; norm_num
    have h_neg15 : (C (-1 / 5 : ℂ) : Polynomial ℂ) = -C (1 / 5 : ℂ) := by
      rw [← map_neg]; congr 1; ring
    have h_25 : (C (2 / 5 : ℂ) : Polynomial ℂ) = C (1 / 5 : ℂ) * C 2 := by
      rw [← map_mul]; congr 1; ring
    have h_c5 : (C (5 : ℂ) : Polynomial ℂ) = 5 := map_ofNat C 5
    have h_c2 : (C (2 : ℂ) : Polynomial ℂ) = 2 := map_ofNat C 2
    rw [h_neg15, h_25, h_c2]
    linear_combination h5 - C (1 / 5 : ℂ) * h_c5
  exact ⟨by omega, by omega, h_coprime, by omega, by omega, h_bez⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.bezout_identity_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bezout_identity_complex

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.bezout_identity_complex_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bezout_identity_complex_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
