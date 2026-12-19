-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Theorem: Bernoulli's Inequality and Equality Characterization
# Markdown Proof: [[Proof of Bernoulli's Inequality]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes Bernoulli's inequality: for every `x ≥ -1` and natural number `n ≥ 1`,
`1 + n * x ≤ (1 + x) ^ n`.
-/
theorem bernoulli_inequality
    (x : ℝ)
    (hx : -1 ≤ x)
    (n : ℕ)
    (hn : 1 ≤ n) :
    1 + (n : ℝ) * x ≤ (1 + x) ^ n := by
  have h1x_nonneg : 0 ≤ 1 + x := by linarith
  -- Milestone 1: Perform induction starting from `n = 1`.
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    -- Milestone 2: Multiply the inductive hypothesis by `1 + x ≥ 0` and drop `k * x ^ 2 ≥ 0`.
    have h_step : (1 + (k : ℝ) * x) * (1 + x) ≤ (1 + x) ^ k * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1x_nonneg
    have h_expand : (1 + (k : ℝ) * x) * (1 + x) = 1 + ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 := by
      ring
    have h_quad : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
    have h_pow : (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := pow_succ (1 + x) k
    push_cast
    linarith

/--
Establishes the strict form of Bernoulli's inequality: for every `x ≥ -1` with `x ≠ 0`
and every natural number `n ≥ 2`, `1 + n * x < (1 + x) ^ n`.
-/
theorem bernoulli_inequality_strict
    (x : ℝ)
    (hx : -1 ≤ x)
    (hx_ne : x ≠ 0)
    (n : ℕ)
    (hn : 2 ≤ n) :
    1 + (n : ℝ) * x < (1 + x) ^ n := by
  -- Milestone 1: Handle the boundary case `x = -1` directly.
  by_cases hx_neg1 : x = -1
  · subst hx_neg1
    have h_lhs : 1 + (n : ℝ) * (-1) = 1 - (n : ℝ) := by ring
    have h_rhs : (1 + (-1 : ℝ)) ^ n = 0 := by
      rw [add_neg_cancel]
      exact zero_pow (by omega)
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  · -- Milestone 2: For `x > -1`, prove the strict inequality by induction from `n = 2`.
    have h1x_pos : 0 < 1 + x := by
      have : -1 < x := lt_of_le_of_ne hx (Ne.symm hx_neg1)
      linarith
    have hx_sq_pos : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
    induction n, hn using Nat.le_induction with
    | base =>
      have h_sq : (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 := by ring
      push_cast
      linarith
    | succ k hk ih =>
      have h_step : (1 + (k : ℝ) * x) * (1 + x) < (1 + x) ^ k * (1 + x) :=
        mul_lt_mul_of_pos_right ih h1x_pos
      have h_expand : (1 + (k : ℝ) * x) * (1 + x) = 1 + ((k : ℝ) + 1) * x + (k : ℝ) * x ^ 2 := by
        ring
      have h_quad : 0 ≤ (k : ℝ) * x ^ 2 := by positivity
      have h_pow : (1 + x) ^ (k + 1) = (1 + x) ^ k * (1 + x) := pow_succ (1 + x) k
      push_cast
      linarith

/--
Characterizes equality in Bernoulli's inequality: for `x ≥ -1` and `n ≥ 1`,
`(1 + x) ^ n = 1 + n * x` if and only if `n = 1` or `x = 0`.
-/
theorem bernoulli_inequality_eq_iff
    (x : ℝ)
    (hx : -1 ≤ x)
    (n : ℕ)
    (hn : 1 ≤ n) :
    (1 + x) ^ n = 1 + (n : ℝ) * x ↔ n = 1 ∨ x = 0 := by
  constructor
  · intro h_eq
    by_contra h_neither
    push Not at h_neither
    have hn2 : 2 ≤ n := by omega
    have h_strict : 1 + (n : ℝ) * x < (1 + x) ^ n :=
      bernoulli_inequality_strict x hx h_neither.2 n hn2
    linarith
  · rintro (rfl | rfl)
    · simp
    · simp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `bernoulli_inequality_strict` are jointly satisfiable
by `x = 1 / 2` and `n = 3`.
-/
lemma bernoulli_inequality_witness :
    ∃ (x : ℝ) (n : ℕ),
      -1 ≤ x ∧
      x ≠ 0 ∧
      2 ≤ n := by
  refine ⟨1 / 2, 3, by norm_num, by norm_num, by omega⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.bernoulli_inequality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulli_inequality

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.bernoulli_inequality_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulli_inequality_strict

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.bernoulli_inequality_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulli_inequality_eq_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.bernoulli_inequality_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bernoulli_inequality_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
