-- Zone 1: Targeted Imports
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.ComputeDegree

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 4 - Polynomials / Chapter 1
# Target: Factor Theorem
# Markdown Proof: [[Proof of the Factor Theorem]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 4 (978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from ℝ and ℂ to an arbitrary field `F` via Mathlib's canonical `Polynomial F`.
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
Factor Theorem: Let `F` be a field, `m ≥ 1`, `p : Polynomial F` with `p.natDegree = m`,
and `r : F`. Then `r` is a root of `p` if and only if there exists `q : Polynomial F`
with `q.natDegree = m - 1` such that `p = (X - C r) * q`.
-/
theorem factor_theorem
    {m : ℕ}
    (p : Polynomial F)
    (r : F)
    (h_deg : p.natDegree = m)
    (h_m : m ≥ 1) :
    p.eval r = 0 ↔ ∃ q : Polynomial F, q.natDegree = m - 1 ∧ p = (X - C r) * q := by
  constructor
  · intro h_eval
    have h_dvd : X - C r ∣ p := Polynomial.dvd_iff_isRoot.mpr h_eval
    rcases h_dvd with ⟨q, h_eq⟩
    have h_p_ne : p ≠ 0 := by
      intro h_zero
      rw [h_zero, natDegree_zero] at h_deg
      omega
    have h_q_ne : q ≠ 0 := by
      intro h_zero
      rw [h_zero, mul_zero] at h_eq
      exact h_p_ne h_eq
    have h_deg_mul : p.natDegree = (X - C r).natDegree + q.natDegree := by
      rw [h_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r) h_q_ne]
    rw [Polynomial.natDegree_X_sub_C r, h_deg] at h_deg_mul
    exact ⟨q, by omega, h_eq⟩
  · rintro ⟨q, _, h_eq⟩
    rw [h_eq, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `factor_theorem` is instantiated by the non-degenerate witness
`m = 2`, `p(X) = X^2 - 1`, and `r = 1` over `ℚ`, with quotient `q(X) = X + 1`.
-/
lemma factor_theorem_witness :
    ∃ (p q : Polynomial ℚ) (r : ℚ),
      p.natDegree = 2 ∧
      p.eval r = 0 ∧
      q.natDegree = 1 ∧
      p = (X - C r) * q := by
  refine ⟨X ^ 2 - 1, X + 1, 1, ?_, ?_, ?_, ?_⟩
  · compute_degree!
  · simp [eval_sub, eval_pow, eval_X, eval_one]
  · compute_degree!
  · simp only [map_one]
    ring

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.factor_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factor_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.factor_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factor_theorem_witness

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
