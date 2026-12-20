import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Recursive Invariant for Quadratic Denominators

Source:
- `src/Mathematics/Real Analysis 1/Module 5 - Differentiation/Chapter 6 - Primitives.md` (L189–199)
- `Proofs and Derivations/Chapter 6/Proof of Recursive Invariant for Quadratic Denominators.md`

Formalizes:
1. Base primitive: `(Real.arctan x)' = 1 / (x^2 + 1)` on all of `ℝ` (and shifted by any `C : ℝ`).
2. Differential recurrence for `I_n(x) = ∫ dx / (x^2 + 1)^n`: for `n ≥ 1`, if
   `HasDerivAt I_n (1 / (x^2 + 1)^n) x`, then
   `HasDerivAt (fun x => x / (2 * n * (x^2 + 1)^n) + (2 * n - 1) / (2 * n) * I_n x) (1 / (x^2 + 1)^(n + 1)) x`.
3. Generalized quadratic denominator recurrence for `J_n(x; a) = ∫ dx / (x^2 + a^2)^n` (`a > 0`):
   base primitive `((1 / a) * Real.arctan (x / a))' = 1 / (x^2 + a^2)` and recurrence identity.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.RecursiveQuadraticDenominators

/-! ## Zone 1: Parameters and Integrands -/

/-- The standard quadratic-denominator integrand `f_n(x) = 1 / (x^2 + 1)^n`. -/
noncomputable def integrand (n : ℕ) (x : ℝ) : ℝ :=
  1 / (x ^ 2 + 1) ^ n

/-- The generalized quadratic-denominator integrand `g_n(x; a) = 1 / (x^2 + a^2)^n`. -/
noncomputable def genIntegrand (a : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  1 / (x ^ 2 + a ^ 2) ^ n

/-- The recurrence operator mapping a candidate primitive `I` for `f_n` to one for `f_{n+1}`. -/
noncomputable def recurrenceStep (n : ℕ) (I : ℝ → ℝ) (x : ℝ) : ℝ :=
  x / ((2 * n : ℝ) * (x ^ 2 + 1) ^ n) + ((2 * n - 1 : ℝ) / (2 * n : ℝ)) * I x

/-- The generalized recurrence operator for parameter `a`. -/
noncomputable def genRecurrenceStep (a : ℝ) (n : ℕ) (J : ℝ → ℝ) (x : ℝ) : ℝ :=
  x / ((2 * n : ℝ) * a ^ 2 * (x ^ 2 + a ^ 2) ^ n) +
    ((2 * n - 1 : ℝ) / ((2 * n : ℝ) * a ^ 2)) * J x

/-! ## Zone 2: Elementary Positivity Lemmas -/

lemma sq_add_one_pos (x : ℝ) : 0 < x ^ 2 + 1 := by
  positivity

lemma sq_add_one_pow_ne_zero (n : ℕ) (x : ℝ) : (x ^ 2 + 1) ^ n ≠ 0 :=
  pow_ne_zero n (ne_of_gt (sq_add_one_pos x))

lemma sq_add_sq_pos {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 < x ^ 2 + a ^ 2 := by
  positivity

lemma sq_add_sq_pow_ne_zero {a : ℝ} (ha : 0 < a) (n : ℕ) (x : ℝ) :
    (x ^ 2 + a ^ 2) ^ n ≠ 0 :=
  pow_ne_zero n (ne_of_gt (sq_add_sq_pos ha x))

/-! ## Zone 3: Base Primitives (`n = 1`) -/

/-- Proposition 1: `(arctan x)' = 1 / (x^2 + 1)` on all of `ℝ`. -/
theorem hasDerivAt_arctan_base (x : ℝ) :
    HasDerivAt Real.arctan (integrand 1 x) x := by
  have h := Real.hasDerivAt_arctan x
  convert h using 1
  simp [integrand, add_comm]

/-- Proposition 1 with arbitrary integration constant `C : ℝ`. -/
theorem hasDerivAt_arctan_add_const (C x : ℝ) :
    HasDerivAt (fun t => Real.arctan t + C) (integrand 1 x) x :=
  (hasDerivAt_arctan_base x).add_const C

/-- Proposition 3 (base): for `a > 0`, `((1 / a) * arctan (x / a))' = 1 / (x^2 + a^2)`. -/
theorem hasDerivAt_gen_base {a : ℝ} (ha : 0 < a) (x : ℝ) :
    HasDerivAt (fun t => (1 / a) * Real.arctan (t / a)) (genIntegrand a 1 x) x := by
  have h_div : HasDerivAt (fun t => t / a) (1 / a) x :=
    (hasDerivAt_id x).div_const a
  have h_atan : HasDerivAt (fun t => Real.arctan (t / a))
      ((1 / (1 + (x / a) ^ 2)) * (1 / a)) x := by
    have hc := (Real.hasDerivAt_arctan (x / a)).comp x h_div
    exact hc.congr_deriv (by rw [one_div])
  have h_mul := h_atan.const_mul (1 / a)
  convert h_mul using 1
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have h_den : x ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos ha x)
  simp only [genIntegrand, pow_one]
  field_simp [ha_ne, h_den]
  ring

/-! ## Zone 4: Derivative of the Rational Boundary Term -/

private lemma hasDerivAt_sq_add_one_pow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t => (t ^ 2 + 1) ^ n) ((n : ℝ) * (x ^ 2 + 1) ^ (n - 1) * (2 * x)) x := by
  have h_inner : HasDerivAt (fun t => t ^ 2 + 1) (2 * x) x := by
    have h_sq : HasDerivAt (fun t => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact h_sq.add_const (1 : ℝ)
  exact h_inner.pow n

private lemma hasDerivAt_div_sq_add_one_pow {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun t => t / (t ^ 2 + 1) ^ n)
      (((x ^ 2 + 1) - 2 * (n : ℝ) * x ^ 2) / (x ^ 2 + 1) ^ (n + 1)) x := by
  have h_num : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
  have h_den := hasDerivAt_sq_add_one_pow n x
  have h_ne : (x ^ 2 + 1) ^ n ≠ 0 := sq_add_one_pow_ne_zero n x
  have h_q := h_num.div h_den h_ne
  convert h_q using 1
  have h_base_ne : x ^ 2 + 1 ≠ 0 := ne_of_gt (sq_add_one_pos x)
  have h_pow : (x ^ 2 + 1) ^ n = (x ^ 2 + 1) ^ (n - 1) * (x ^ 2 + 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [pow_succ (x ^ 2 + 1) n, h_pow]
  field_simp [h_base_ne, pow_ne_zero (n - 1) h_base_ne]

/-! ## Zone 5: Main Theorem — Differential Recurrence Relation -/

/-- Proposition 2: For any `n ≥ 1` and any function `I` satisfying `I'(x) = 1 / (x^2 + 1)^n`
at `x`, the recurrence step satisfies `(recurrenceStep n I)'(x) = 1 / (x^2 + 1)^(n + 1)`. -/
theorem hasDerivAt_recurrenceStep {n : ℕ} (hn : 1 ≤ n) {I : ℝ → ℝ} {x : ℝ}
    (hI : HasDerivAt I (integrand n x) x) :
    HasDerivAt (recurrenceStep n I) (integrand (n + 1) x) x := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h2n_ne : (2 * n : ℝ) ≠ 0 := by positivity
  have h_base_ne : x ^ 2 + 1 ≠ 0 := ne_of_gt (sq_add_one_pos x)
  have h_term1_raw := (hasDerivAt_div_sq_add_one_pow hn x).const_mul (1 / (2 * n : ℝ))
  have h_term1 : HasDerivAt (fun t => t / ((2 * n : ℝ) * (t ^ 2 + 1) ^ n))
      ((1 / (2 * n : ℝ)) * (((x ^ 2 + 1) - 2 * (n : ℝ) * x ^ 2) / (x ^ 2 + 1) ^ (n + 1))) x :=
    h_term1_raw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc])
  have h_term2 : HasDerivAt (fun t => ((2 * n - 1 : ℝ) / (2 * n : ℝ)) * I t)
      (((2 * n - 1 : ℝ) / (2 * n : ℝ)) * integrand n x) x :=
    hI.const_mul ((2 * n - 1 : ℝ) / (2 * n : ℝ))
  have h_sum := h_term1.add h_term2
  refine h_sum.congr_deriv ?_
  simp only [integrand, pow_succ]
  field_simp [h2n_ne, h_base_ne, pow_ne_zero n h_base_ne]
  ring

/-- Global version of Proposition 2: if `I` is a primitive of `1 / (x^2 + 1)^n` on all of `ℝ`,
then `recurrenceStep n I` is a primitive of `1 / (x^2 + 1)^(n + 1)` on all of `ℝ`. -/
theorem recurrenceStep_is_primitive {n : ℕ} (hn : 1 ≤ n) {I : ℝ → ℝ}
    (hI : ∀ x, HasDerivAt I (integrand n x) x) :
    ∀ x, HasDerivAt (recurrenceStep n I) (integrand (n + 1) x) x :=
  fun x => hasDerivAt_recurrenceStep hn (hI x)

/-! ## Zone 6: Generalized Recurrence (`a > 0`) -/

private lemma hasDerivAt_div_sq_add_sq_pow {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    HasDerivAt (fun t => t / (t ^ 2 + a ^ 2) ^ n)
      (((x ^ 2 + a ^ 2) - 2 * (n : ℝ) * x ^ 2) / (x ^ 2 + a ^ 2) ^ (n + 1)) x := by
  have h_inner : HasDerivAt (fun t => t ^ 2 + a ^ 2) (2 * x) x := by
    have h_sq : HasDerivAt (fun t => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact h_sq.add_const (a ^ 2)
  have h_den := h_inner.pow n
  have h_ne : (x ^ 2 + a ^ 2) ^ n ≠ 0 := sq_add_sq_pow_ne_zero ha n x
  have h_q := (hasDerivAt_id x).div h_den h_ne
  have h_q' : HasDerivAt (fun t => t / (t ^ 2 + a ^ 2) ^ n)
      ((1 * (x ^ 2 + a ^ 2) ^ n - x * ((n : ℝ) * (x ^ 2 + a ^ 2) ^ (n - 1) * (2 * x))) /
        ((x ^ 2 + a ^ 2) ^ n) ^ 2) x := h_q
  refine h_q'.congr_deriv ?_
  have h_base_ne : x ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos ha x)
  have h_pow : (x ^ 2 + a ^ 2) ^ n = (x ^ 2 + a ^ 2) ^ (n - 1) * (x ^ 2 + a ^ 2) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  rw [pow_succ (x ^ 2 + a ^ 2) n, h_pow]
  field_simp [h_base_ne, pow_ne_zero (n - 1) h_base_ne]

/-- Proposition 3: Generalized differential recurrence for `a > 0` and `n ≥ 1`. -/
theorem hasDerivAt_genRecurrenceStep {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 1 ≤ n)
    {J : ℝ → ℝ} {x : ℝ} (hJ : HasDerivAt J (genIntegrand a n x) x) :
    HasDerivAt (genRecurrenceStep a n J) (genIntegrand a (n + 1) x) x := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have h2na2_ne : (2 * n : ℝ) * a ^ 2 ≠ 0 := by positivity
  have h_base_ne : x ^ 2 + a ^ 2 ≠ 0 := ne_of_gt (sq_add_sq_pos ha x)
  have h_term1_raw := (hasDerivAt_div_sq_add_sq_pow ha hn x).const_mul (1 / ((2 * n : ℝ) * a ^ 2))
  have h_term1 : HasDerivAt (fun t => t / ((2 * n : ℝ) * a ^ 2 * (t ^ 2 + a ^ 2) ^ n))
      ((1 / ((2 * n : ℝ) * a ^ 2)) *
        (((x ^ 2 + a ^ 2) - 2 * (n : ℝ) * x ^ 2) / (x ^ 2 + a ^ 2) ^ (n + 1))) x :=
    h_term1_raw.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc])
  have h_term2 := hJ.const_mul (((2 * n - 1 : ℝ) / ((2 * n : ℝ) * a ^ 2)))
  have h_sum := h_term1.add h_term2
  refine h_sum.congr_deriv ?_
  simp only [genIntegrand, pow_succ]
  field_simp [ha_ne, h2na2_ne, h_base_ne, pow_ne_zero n h_base_ne]
  ring

/-! ## Zone 7: Non-Vacuity Witness (`n = 2`) -/

/-- Explicit primitive `I_2(x) = x / (2 * (x^2 + 1)) + (1/2) * arctan(x)`. -/
noncomputable def I2 (x : ℝ) : ℝ :=
  recurrenceStep 1 Real.arctan x

/-- Non-vacuity witness: `I2` is a primitive of `1 / (x^2 + 1)^2` on all of `ℝ`. -/
theorem hasDerivAt_I2 (x : ℝ) : HasDerivAt I2 (integrand 2 x) x :=
  hasDerivAt_recurrenceStep (le_refl 1) (hasDerivAt_arctan_base x)

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.RecursiveQuadraticDenominators
