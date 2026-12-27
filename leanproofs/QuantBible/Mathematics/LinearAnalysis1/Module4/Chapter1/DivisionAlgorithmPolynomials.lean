-- Zone 1: Targeted Imports
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 4 - Polynomials / Chapter 1
# Target: Division Algorithm for Polynomials
# Markdown Proof: [[Proof of the Division Algorithm for Polynomials]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 4 (978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from ℝ and ℂ to an arbitrary field `F` via Mathlib's canonical `Polynomial F`
  and `Polynomial.degree : Polynomial F → WithBot ℕ` (where `⊥` represents `-∞`).
  Additional Lean-only technical typeclasses: `[Field F]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

open Polynomial

variable {F : Type*} [Field F]

-- Zone 5: Primary Target Theorem

/--
**Division Algorithm for Polynomials.** For any field `F` and polynomials `p, s : Polynomial F`
with `s ≠ 0`, there exist unique `q, r : Polynomial F` such that `p = s * q + r` and
`r.degree < s.degree`.
-/
theorem division_algorithm_polynomials
    (p s : Polynomial F)
    (h_s : s ≠ 0) :
    ∃! qr : Polynomial F × Polynomial F,
      p = s * qr.1 + qr.2 ∧ qr.2.degree < s.degree := by
  refine ⟨⟨p / s, p % s⟩, ?_, ?_⟩
  · refine ⟨?_, Polynomial.degree_mod_lt p h_s⟩
    dsimp only
    calc p = p % s + s * (p / s) := (EuclideanDomain.mod_add_div p s).symm
      _ = s * (p / s) + p % s := add_comm _ _
  · rintro ⟨q, r⟩ ⟨h_eq, h_deg⟩
    dsimp only at h_eq h_deg
    have h_div : p % s + s * (p / s) = p := EuclideanDomain.mod_add_div p s
    have h_rem_lt : (p % s).degree < s.degree := Polynomial.degree_mod_lt p h_s
    have h_sub : s * (q - p / s) = p % s - r := by
      have h_bal : s * q + r = p % s + s * (p / s) := by rw [← h_eq, h_div]
      calc s * (q - p / s) = (s * q + r) - s * (p / s) - r := by ring
        _ = (p % s + s * (p / s)) - s * (p / s) - r := by rw [h_bal]
        _ = p % s - r := by ring
    have h_q_sub : q - p / s = 0 := by
      by_contra h_ne
      have h_rhs_lt : (p % s - r).degree < s.degree :=
        lt_of_le_of_lt (Polynomial.degree_sub_le (p % s) r) (max_lt h_rem_lt h_deg)
      have h_lhs_eq : (s * (q - p / s)).degree = s.degree + (q - p / s).degree :=
        Polynomial.degree_mul
      have h_s_ne_bot : s.degree ≠ ⊥ := mt Polynomial.degree_eq_bot.mp h_s
      have h_q_ne_bot : (q - p / s).degree ≠ ⊥ := mt Polynomial.degree_eq_bot.mp h_ne
      obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp h_s_ne_bot
      obtain ⟨k, hk⟩ := WithBot.ne_bot_iff_exists.mp h_q_ne_bot
      have h_ge : s.degree ≤ (s * (q - p / s)).degree := by
        rw [h_lhs_eq, ← hm, ← hk]
        exact WithBot.coe_le_coe.mpr (Nat.le_add_right m k)
      rw [h_sub] at h_ge
      exact not_lt_of_ge h_ge h_rhs_lt
    have h_q : q = p / s := sub_eq_zero.mp h_q_sub
    have h_r : r = p % s := by
      rw [h_q] at h_eq
      have h_bal : s * (p / s) + r = s * (p / s) + p % s := by
        calc s * (p / s) + r = p := h_eq.symm
          _ = p % s + s * (p / s) := h_div.symm
          _ = s * (p / s) + p % s := add_comm _ _
      exact add_left_cancel h_bal
    exact Prod.ext h_q h_r

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the division algorithm theorem is instantiated by the explicit witness
`p(X) = X^3 + 1` and `s(X) = X^2 + 1` over `ℚ`, with quotient `q(X) = X` and remainder
`r(X) = 1 - X` satisfying `deg(r) = 1 < 2 = deg(s)`.
-/
lemma division_algorithm_polynomials_witness :
    ∃ (p s q r : Polynomial ℚ),
      s ≠ 0 ∧
      p = s * q + r ∧
      r.degree = (1 : ℕ) ∧
      s.degree = (2 : ℕ) ∧
      r.degree < s.degree := by
  refine ⟨X ^ 3 + 1, X ^ 2 + 1, X, 1 - X, ?_, ?_, ?_, ?_, ?_⟩
  · intro h_zero
    have h_deg : (X ^ 2 + 1 : Polynomial ℚ).degree = (2 : ℕ) := by compute_degree!
    rw [h_zero, Polynomial.degree_zero] at h_deg
    exact absurd h_deg (by decide)
  · ring
  · compute_degree!
  · compute_degree!
  · have hr : (1 - X : Polynomial ℚ).degree = (1 : ℕ) := by compute_degree!
    have hs : (X ^ 2 + 1 : Polynomial ℚ).degree = (2 : ℕ) := by compute_degree!
    rw [hr, hs]
    decide

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.division_algorithm_polynomials' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms division_algorithm_polynomials

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.division_algorithm_polynomials_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms division_algorithm_polynomials_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
