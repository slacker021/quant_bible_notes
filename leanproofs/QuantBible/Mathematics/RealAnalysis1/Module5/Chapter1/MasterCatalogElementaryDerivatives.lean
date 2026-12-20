import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 1 - Differentiable Functions
# Target: Theorem: Master Catalog of Elementary Derivatives (Part 1)
# Markdown Proof: [[Proof of the Master Catalog of Elementary Derivatives]]
# Primary Source: Tao, Terence, *Analysis I*, 4th ed., 2022, Chapter 10 (ISBN: 978-9811972614)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The excluded trigonometric poles are expressed directly via their non-vanishing
  denominator conditions `Real.cos x ≠ 0` and `Real.sin x ≠ 0`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- All elementary functions are expressed directly via canonical Mathlib primitives.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Relates non-vanishing of the cosine function to the standard pole-exclusion condition.
-/
private lemma cos_ne_zero_of_not_pi_div_two_add_int_mul_pi
    (x : ℝ)
    (h_dom : ∀ n : ℤ, x ≠ Real.pi / 2 + n * Real.pi) :
    Real.cos x ≠ 0 := by
  intro h_zero
  have h_sin : Real.sin (Real.pi / 2 - x) = 0 := by
    rw [Real.sin_pi_div_two_sub, h_zero]
  rw [Real.sin_eq_zero_iff] at h_sin
  obtain ⟨k, hk⟩ := h_sin
  have h_eq : x = Real.pi / 2 + ((-k : ℤ) : ℝ) * Real.pi := by
    push_cast
    linarith
  exact h_dom (-k) h_eq

/--
Relates non-vanishing of the sine function to the standard pole-exclusion condition.
-/
private lemma sin_ne_zero_of_not_int_mul_pi
    (x : ℝ)
    (h_dom : ∀ n : ℤ, x ≠ n * Real.pi) :
    Real.sin x ≠ 0 := by
  intro h_zero
  rw [Real.sin_eq_zero_iff] at h_zero
  obtain ⟨k, hk⟩ := h_zero
  exact h_dom k hk.symm

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Theorem1
/--
Derivative of a monomial `x^n` for a positive natural exponent `n` and any `x ∈ ℝ`.
-/
theorem hasDerivAt_monomial
    (n : ℕ)
    (hn : 0 < n)
    (x : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ n) ((n : ℝ) * x ^ (n - 1)) x := by
  have _ : 1 ≤ n := hn
  exact hasDerivAt_pow n x

/--
Derivative of the constant function `1` at any `x ∈ ℝ`.
-/
theorem hasDerivAt_const_one (x : ℝ) :
    HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 x :=
  hasDerivAt_const x 1

/--
Certifies that the hypotheses of `hasDerivAt_monomial` are jointly satisfiable
by a non-constant monomial.
-/
lemma hasDerivAt_monomial_witness :
    ∃ (n : ℕ) (x : ℝ), 0 < n ∧ x ^ n ≠ 0 ∧ (fun t : ℝ => t ^ n) 0 ≠ (fun t : ℝ => t ^ n) x := by
  refine ⟨2, 1, by norm_num, by norm_num, ?_⟩
  norm_num
end Theorem1

section Theorem2
/--
Derivative of the general real power function `x^α` for `α ∈ ℝ` and `x > 0`.
-/
theorem hasDerivAt_general_power
    (α : ℝ)
    (x : ℝ)
    (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ α) (α * x ^ (α - 1)) x := by
  have h_ne : x ≠ 0 := ne_of_gt hx
  exact Real.hasDerivAt_rpow_const (Or.inl h_ne)

/--
Certifies that the hypotheses of `hasDerivAt_general_power` are jointly satisfiable
with a strictly positive point and non-degenerate exponent.
-/
lemma hasDerivAt_general_power_witness :
    ∃ (α x : ℝ), 0 < x ∧ α ≠ 0 := by
  exact ⟨(1 : ℝ) / 2, 4, by norm_num, by norm_num⟩
end Theorem2

section Theorem3
/--
Derivative of the natural exponential function `e^x` at any `x ∈ ℝ`.
-/
theorem hasDerivAt_natural_exp (x : ℝ) :
    HasDerivAt Real.exp (Real.exp x) x :=
  Real.hasDerivAt_exp x
end Theorem3

section Theorem4
/--
Derivative of the trigonometric sine function `sin x` at any `x ∈ ℝ`.
-/
theorem hasDerivAt_trig_sin (x : ℝ) :
    HasDerivAt Real.sin (Real.cos x) x :=
  Real.hasDerivAt_sin x
end Theorem4

section Theorem5
/--
Derivative of the trigonometric cosine function `cos x` at any `x ∈ ℝ`.
-/
theorem hasDerivAt_trig_cos (x : ℝ) :
    HasDerivAt Real.cos (-Real.sin x) x :=
  Real.hasDerivAt_cos x
end Theorem5

section Theorem6
/--
Derivative of the trigonometric tangent function `tan x` on `ℝ \ {π/2 + nπ | n ∈ ℤ}`.
-/
theorem hasDerivAt_trig_tan
    (x : ℝ)
    (h_dom : ∀ n : ℤ, x ≠ Real.pi / 2 + n * Real.pi) :
    HasDerivAt Real.tan ((1 / Real.cos x) ^ 2) x := by
  have h_cos : Real.cos x ≠ 0 := cos_ne_zero_of_not_pi_div_two_add_int_mul_pi x h_dom
  have h_raw := (Real.hasDerivAt_sin x).div (Real.hasDerivAt_cos x) h_cos
  have h_eq : Real.sin / Real.cos = Real.tan := by
    funext t
    exact (Real.tan_eq_sin_div_cos t).symm
  rw [h_eq] at h_raw
  convert h_raw using 1
  have h_pyth : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  field_simp [h_cos]
  linarith

/--
Certifies that the domain condition of `hasDerivAt_trig_tan` is satisfiable.
-/
lemma hasDerivAt_trig_tan_witness :
    ∃ x : ℝ, (∀ n : ℤ, x ≠ Real.pi / 2 + n * Real.pi) := by
  refine ⟨0, ?_⟩
  intro n hn
  have h_sin : Real.sin (Real.pi / 2 - 0) = 0 := by
    rw [show Real.pi / 2 - 0 = ((-n : ℤ) : ℝ) * Real.pi by push_cast; linarith]
    rw [Real.sin_eq_zero_iff]
    exact ⟨-n, rfl⟩
  rw [sub_zero, Real.sin_pi_div_two] at h_sin
  norm_num at h_sin
end Theorem6

section Theorem7
/--
Derivative of the trigonometric cosecant function `1 / sin x` on `ℝ \ {nπ | n ∈ ℤ}`.
-/
theorem hasDerivAt_trig_csc
    (x : ℝ)
    (h_dom : ∀ n : ℤ, x ≠ n * Real.pi) :
    HasDerivAt (fun t : ℝ => 1 / Real.sin t) (-(1 / Real.sin x) * (Real.cos x / Real.sin x)) x := by
  have h_sin : Real.sin x ≠ 0 := sin_ne_zero_of_not_int_mul_pi x h_dom
  have h_raw := (hasDerivAt_const x (1 : ℝ)).div (Real.hasDerivAt_sin x) h_sin
  convert h_raw using 1
  field_simp [h_sin]
  ring

/--
Certifies that the domain condition of `hasDerivAt_trig_csc` is satisfiable.
-/
lemma hasDerivAt_trig_csc_witness :
    ∃ x : ℝ, (∀ n : ℤ, x ≠ n * Real.pi) := by
  refine ⟨Real.pi / 2, ?_⟩
  intro n hn
  have h_sin : Real.sin (Real.pi / 2) = 0 := by
    rw [hn, Real.sin_eq_zero_iff]
    exact ⟨n, rfl⟩
  rw [Real.sin_pi_div_two] at h_sin
  norm_num at h_sin
end Theorem7

section Theorem8
/--
Derivative of the trigonometric secant function `1 / cos x` on `ℝ \ {π/2 + nπ | n ∈ ℤ}`.
-/
theorem hasDerivAt_trig_sec
    (x : ℝ)
    (h_dom : ∀ n : ℤ, x ≠ Real.pi / 2 + n * Real.pi) :
    HasDerivAt (fun t : ℝ => 1 / Real.cos t) ((1 / Real.cos x) * Real.tan x) x := by
  have h_cos : Real.cos x ≠ 0 := cos_ne_zero_of_not_pi_div_two_add_int_mul_pi x h_dom
  have h_raw := (hasDerivAt_const x (1 : ℝ)).div (Real.hasDerivAt_cos x) h_cos
  convert h_raw using 1
  rw [Real.tan_eq_sin_div_cos]
  field_simp [h_cos]
  ring
end Theorem8

section Theorem9
/--
Derivative of the trigonometric cotangent function `cos x / sin x` on `ℝ \ {nπ | n ∈ ℤ}`.
-/
theorem hasDerivAt_trig_cot
    (x : ℝ)
    (h_dom : ∀ n : ℤ, x ≠ n * Real.pi) :
    HasDerivAt (fun t : ℝ => Real.cos t / Real.sin t) (-(1 / Real.sin x) ^ 2) x := by
  have h_sin : Real.sin x ≠ 0 := sin_ne_zero_of_not_int_mul_pi x h_dom
  have h_raw := (Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) h_sin
  convert h_raw using 1
  have h_pyth : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
  field_simp [h_sin]
  linarith
end Theorem9

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_monomial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_monomial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_const_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_const_one

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_monomial_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_monomial_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_general_power' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_general_power

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_general_power_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_general_power_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_natural_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_natural_exp

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_trig_sin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_trig_sin

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_trig_cos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_trig_cos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_trig_tan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_trig_tan

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_trig_tan_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_trig_tan_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_trig_csc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_trig_csc

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_trig_csc_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_trig_csc_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_trig_sec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_trig_sec

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.hasDerivAt_trig_cot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_trig_cot

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
