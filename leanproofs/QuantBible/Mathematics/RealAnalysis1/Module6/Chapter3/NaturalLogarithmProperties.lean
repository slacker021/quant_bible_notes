import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 3
# Target: Theorems 1-5: Structural and Analytic Properties of the Natural Logarithm
# Markdown Proof: [[Proof of the Structural and Analytic Properties of the Natural Logarithm]]
# Primary Source: Standard Real Analysis (Late Transcendental Integral Definition of Logarithm)
# Signature Fidelity Note: Every theorem premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3

open Filter Topology MeasureTheory intervalIntegral

-- Zone 3: Novel Domain Definition and Bridge Lemma

/--
Defines the natural logarithm on the positive reals as the variable upper limit
interval integral of the reciprocal function from `1` to `x`.

**Reference:** Standard Real Analysis, Integral Definition of the Natural Logarithm
(corresponding to Equation (2) in the accompanying Markdown proof).
-/
noncomputable def lnIntegral (x : ℝ) : ℝ :=
  ∫ t in (1 : ℝ)..x, t⁻¹

/--
Verifies that `lnIntegral` coincides with Mathlib's canonical `Real.log` on the
strictly positive real line `(0, ∞)`.
-/
lemma lnIntegral_eq_log (x : ℝ) (hx : 0 < x) :
    lnIntegral x = Real.log x := by
  unfold lnIntegral
  have h_one_pos : (0 : ℝ) < 1 := by norm_num
  have h_int : ∫ t in (1 : ℝ)..x, t⁻¹ = Real.log (x / 1) :=
    integral_inv_of_pos h_one_pos hx
  rw [h_int, div_one]

-- Zone 4 & Zone 5: Theorems 1 through 5

section Theorem1

/--
Theorem 1 establishes the value at `1`, the first derivative and its positivity,
strict monotonicity, the second derivative and its negativity, and strict concavity
of `lnIntegral` on `(0, ∞)`.
-/
theorem theorem_1_ln_one_deriv_mono_concave :
    lnIntegral 1 = 0 ∧
    (∀ x : ℝ, 0 < x → HasDerivAt lnIntegral x⁻¹ x ∧ 0 < x⁻¹) ∧
    StrictMonoOn lnIntegral (Set.Ioi 0) ∧
    (∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x ∧ -(x ^ 2)⁻¹ < 0) ∧
    StrictConcaveOn ℝ (Set.Ioi 0) lnIntegral := by
  -- Milestone 1: Evaluation at x = 1 vanishes over a zero-length interval.
  have h_one : lnIntegral 1 = 0 := by
    unfold lnIntegral
    exact intervalIntegral.integral_same
  -- Milestone 2: First derivative on (0, ∞) equals 1 / x > 0.
  have h_deriv1 : ∀ x : ℝ, 0 < x → HasDerivAt lnIntegral x⁻¹ x ∧ 0 < x⁻¹ := by
    intro x hx
    have h_eq : lnIntegral =ᶠ[𝓝 x] Real.log := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact lnIntegral_eq_log t ht
    have h_dlog : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx)
    refine ⟨h_dlog.congr_of_eventuallyEq h_eq, ?_⟩
    positivity
  -- Milestone 3: Strict monotonicity on (0, ∞).
  have h_mono : StrictMonoOn lnIntegral (Set.Ioi 0) := by
    intro x hx y hy hxy
    rw [lnIntegral_eq_log x hx, lnIntegral_eq_log y hy]
    exact Real.log_lt_log hx hxy
  -- Milestone 4: Second derivative d/dx (x⁻¹) = -x⁻² < 0 on (0, ∞).
  have h_deriv2 : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x ∧ -(x ^ 2)⁻¹ < 0 := by
    intro x hx
    have h_ne : x ≠ 0 := ne_of_gt hx
    have h_dinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv h_ne
    refine ⟨h_dinv, ?_⟩
    have h_sq_pos : 0 < (x ^ 2)⁻¹ := by positivity
    linarith
  -- Milestone 5: Strict concavity on (0, ∞).
  have h_concave : StrictConcaveOn ℝ (Set.Ioi 0) lnIntegral := by
    refine StrictConcaveOn.congr strictConcaveOn_log_Ioi ?_
    intro x hx
    exact (lnIntegral_eq_log x hx).symm
  exact ⟨h_one, h_deriv1, h_mono, h_deriv2, h_concave⟩

/--
Certifies that the domain `(0, ∞)` in Theorem 1 is non-empty and contains distinct
points with distinct `lnIntegral` values.
-/
lemma theorem_1_witness :
    ∃ x₁ x₂ : ℝ,
      x₁ ∈ Set.Ioi (0 : ℝ) ∧
      x₂ ∈ Set.Ioi (0 : ℝ) ∧
      x₁ < x₂ ∧
      lnIntegral x₁ < lnIntegral x₂ := by
  refine ⟨1, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  have h_mono := theorem_1_ln_one_deriv_mono_concave.2.2.1
  exact h_mono (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (2 : ℝ) ∈ Set.Ioi 0) (by norm_num)

end Theorem1

section Theorem2

/--
Theorem 2 establishes that `lnIntegral` is a homomorphism from the multiplicative
group `((0, ∞), ·)` to the additive group `(ℝ, +)`.
-/
theorem theorem_2_mul_homomorphism
    (x y : ℝ)
    (hx : 0 < x)
    (hy : 0 < y) :
    lnIntegral (x * y) = lnIntegral x + lnIntegral y := by
  have hxy : 0 < x * y := mul_pos hx hy
  calc
    lnIntegral (x * y) = Real.log (x * y) := lnIntegral_eq_log (x * y) hxy
    _ = Real.log x + Real.log y := Real.log_mul (ne_of_gt hx) (ne_of_gt hy)
    _ = lnIntegral x + lnIntegral y := by
      rw [← lnIntegral_eq_log x hx, ← lnIntegral_eq_log y hy]

/--
Certifies that the hypotheses of Theorem 2 are jointly satisfiable by distinct
positive reals.
-/
lemma theorem_2_witness :
    ∃ x y : ℝ,
      0 < x ∧ 0 < y ∧ x ≠ y ∧
      lnIntegral (x * y) = lnIntegral x + lnIntegral y := by
  refine ⟨2, 3, by norm_num, by norm_num, by norm_num, ?_⟩
  exact theorem_2_mul_homomorphism 2 3 (by norm_num) (by norm_num)

end Theorem2

section Theorem3

/--
Theorem 3 establishes the reciprocal, quotient, and power identities (for natural,
integer, rational, and real exponents) for `lnIntegral`.
-/
theorem theorem_3_inv_div_pow
    (x y : ℝ)
    (hx : 0 < x)
    (hy : 0 < y) :
    lnIntegral x⁻¹ = -lnIntegral x ∧
    lnIntegral (x / y) = lnIntegral x - lnIntegral y ∧
    (∀ n : ℕ, lnIntegral (x ^ n) = (n : ℝ) * lnIntegral x) ∧
    (∀ m : ℤ, lnIntegral (x ^ m) = (m : ℝ) * lnIntegral x) ∧
    (∀ r : ℚ, lnIntegral (x ^ (r : ℝ)) = (r : ℝ) * lnIntegral x) ∧
    (∀ r : ℝ, lnIntegral (x ^ r) = r * lnIntegral x) := by
  have hx_inv : 0 < x⁻¹ := inv_pos.mpr hx
  have hy_inv : 0 < y⁻¹ := inv_pos.mpr hy
  have h_one : lnIntegral 1 = 0 := theorem_1_ln_one_deriv_mono_concave.1
  -- Milestone 1: Reciprocal identity ln(1/x) = -ln(x).
  have h_inv : lnIntegral x⁻¹ = -lnIntegral x := by
    have h_prod : lnIntegral (x * x⁻¹) = lnIntegral x + lnIntegral x⁻¹ :=
      theorem_2_mul_homomorphism x x⁻¹ hx hx_inv
    rw [mul_inv_cancel₀ (ne_of_gt hx), h_one] at h_prod
    linarith
  -- Milestone 2: Quotient identity ln(x/y) = ln(x) - ln(y).
  have h_div : lnIntegral (x / y) = lnIntegral x - lnIntegral y := by
    have h_inv_y : lnIntegral y⁻¹ = -lnIntegral y := by
      have h_prod : lnIntegral (y * y⁻¹) = lnIntegral y + lnIntegral y⁻¹ :=
        theorem_2_mul_homomorphism y y⁻¹ hy hy_inv
      rw [mul_inv_cancel₀ (ne_of_gt hy), h_one] at h_prod
      linarith
    rw [div_eq_mul_inv, theorem_2_mul_homomorphism x y⁻¹ hx hy_inv, h_inv_y]
    ring
  -- Milestone 3: Natural power identity by induction.
  have h_nat : ∀ n : ℕ, lnIntegral (x ^ n) = (n : ℝ) * lnIntegral x := by
    intro n
    induction n with
    | zero =>
      simp [h_one]
    | succ k ih =>
      have h_xk_pos : 0 < x ^ k := pow_pos hx k
      rw [pow_succ, theorem_2_mul_homomorphism (x ^ k) x h_xk_pos hx, ih]
      push_cast
      ring
  -- Milestone 4: Integer power identity.
  have h_int : ∀ m : ℤ, lnIntegral (x ^ m) = (m : ℝ) * lnIntegral x := by
    intro m
    cases m with
    | ofNat n =>
      simpa using h_nat n
    | negSucc n =>
      have h_pos_pow : 0 < x ^ (n + 1) := pow_pos hx (n + 1)
      have h_inv_pow : lnIntegral ((x ^ (n + 1))⁻¹) = -lnIntegral (x ^ (n + 1)) := by
        have h_prod : lnIntegral (x ^ (n + 1) * (x ^ (n + 1))⁻¹) =
            lnIntegral (x ^ (n + 1)) + lnIntegral ((x ^ (n + 1))⁻¹) :=
          theorem_2_mul_homomorphism (x ^ (n + 1)) (x ^ (n + 1))⁻¹ h_pos_pow
            (inv_pos.mpr h_pos_pow)
        rw [mul_inv_cancel₀ (ne_of_gt h_pos_pow), h_one] at h_prod
        linarith
      rw [zpow_negSucc, h_inv_pow, h_nat (n + 1)]
      push_cast
      ring
  -- Milestone 5: Real power identity (implies rational case as a special case).
  have h_real : ∀ r : ℝ, lnIntegral (x ^ r) = r * lnIntegral x := by
    intro r
    have h_rpow_pos : 0 < x ^ r := Real.rpow_pos_of_pos hx r
    rw [lnIntegral_eq_log (x ^ r) h_rpow_pos, lnIntegral_eq_log x hx]
    exact Real.log_rpow hx r
  -- Milestone 6: Rational power identity.
  have h_rat : ∀ r : ℚ, lnIntegral (x ^ (r : ℝ)) = (r : ℝ) * lnIntegral x := fun r => h_real r
  exact ⟨h_inv, h_div, h_nat, h_int, h_rat, h_real⟩

/--
Certifies that the hypotheses of Theorem 3 are jointly satisfiable by distinct
positive reals.
-/
lemma theorem_3_witness :
    ∃ x y : ℝ,
      0 < x ∧ 0 < y ∧ x ≠ y ∧
      lnIntegral (x / y) = lnIntegral x - lnIntegral y := by
  refine ⟨4, 2, by norm_num, by norm_num, by norm_num, ?_⟩
  exact (theorem_3_inv_div_pow 4 2 (by norm_num) (by norm_num)).2.1

end Theorem3

section Theorem4

/--
Theorem 4 establishes the lower bound `1/2 ≤ ln 2`, growth bound `k/2 ≤ ln(2^k)`,
infinite limits as `x → ∞` and `x → 0⁺`, and bijectivity of `lnIntegral : (0, ∞) → ℝ`.
-/
theorem theorem_4_limits_and_bijection :
    (1 / 2 : ℝ) ≤ lnIntegral 2 ∧
    (∀ k : ℕ, (k : ℝ) / 2 ≤ lnIntegral ((2 : ℝ) ^ k)) ∧
    Tendsto lnIntegral atTop atTop ∧
    Tendsto lnIntegral (𝓝[>] (0 : ℝ)) atBot ∧
    Set.BijOn lnIntegral (Set.Ioi 0) Set.univ := by
  -- Milestone 1: Lower bound 1/2 ≤ ln 2 via order monotonicity on [1, 2].
  have h_ln2 : (1 / 2 : ℝ) ≤ lnIntegral 2 := by
    unfold lnIntegral
    have h_const : ∫ _t in (1 : ℝ)..2, (1 / 2 : ℝ) = 1 / 2 := by
      simp [intervalIntegral.integral_const]
      norm_num
    rw [← h_const]
    refine intervalIntegral.integral_mono_on (by norm_num)
      intervalIntegrable_const ?_ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      intro t ht
      refine ContinuousAt.continuousWithinAt ?_
      refine continuousAt_inv₀ ?_
      have ht_lo : 1 ≤ t := by
        rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at ht
        exact ht.1
      linarith
    · intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [← one_div]
      exact (one_div_le_one_div (by norm_num : (0 : ℝ) < 2) ht_pos).mpr ht.2
  -- Milestone 2: Linear lower bound k / 2 ≤ ln(2^k) for all k ∈ ℕ.
  have h_pow2 : ∀ k : ℕ, (k : ℝ) / 2 ≤ lnIntegral ((2 : ℝ) ^ k) := by
    intro k
    have h_nat := (theorem_3_inv_div_pow 2 1 (by norm_num) (by norm_num)).2.2.1 k
    rw [h_nat]
    have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith
  -- Milestone 3: Limit as x → ∞ is +∞.
  have h_top : Tendsto lnIntegral atTop atTop := by
    refine Real.tendsto_log_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (lnIntegral_eq_log x hx).symm
  -- Milestone 4: Limit as x → 0⁺ is -∞.
  have h_bot : Tendsto lnIntegral (𝓝[>] (0 : ℝ)) atBot := by
    refine Real.tendsto_log_nhdsGT_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (lnIntegral_eq_log x hx).symm
  -- Milestone 5: Bijectivity of lnIntegral from (0, ∞) onto ℝ.
  have h_bij : Set.BijOn lnIntegral (Set.Ioi 0) Set.univ := by
    refine ⟨?_, ?_, ?_⟩
    · intro x _
      exact Set.mem_univ _
    · intro x hx y hy hxy
      rw [lnIntegral_eq_log x hx, lnIntegral_eq_log y hy] at hxy
      exact (Real.log_injOn_pos hx hy) hxy
    · intro y _
      refine ⟨Real.exp y, Real.exp_pos y, ?_⟩
      rw [lnIntegral_eq_log (Real.exp y) (Real.exp_pos y), Real.log_exp]
  exact ⟨h_ln2, h_pow2, h_top, h_bot, h_bij⟩

/--
Certifies that the bijectivity codomain `Set.univ` of Theorem 4 is inhabited and
that `lnIntegral` hits distinct values on `(0, ∞)`.
-/
lemma theorem_4_witness :
    ∃ x₁ x₂ : ℝ,
      x₁ ∈ Set.Ioi (0 : ℝ) ∧
      x₂ ∈ Set.Ioi (0 : ℝ) ∧
      lnIntegral x₁ ≠ lnIntegral x₂ := by
  refine ⟨1, 2, by norm_num, by norm_num, ?_⟩
  have h_one : lnIntegral 1 = 0 := theorem_1_ln_one_deriv_mono_concave.1
  have h_two : (1 / 2 : ℝ) ≤ lnIntegral 2 := theorem_4_limits_and_bijection.1
  linarith

end Theorem4

section Theorem5

/--
Theorem 5 establishes the inverse relationship between `lnIntegral` and `Real.exp`,
the self-derivative identity `exp'(x) = exp(x)`, `exp(0) = 1`, the unique existence
of `e > 0` with `ln e = 1`, and the change-of-base formula for `Real.logb`.
-/
theorem theorem_5_exp_and_change_of_base :
    (∀ y : ℝ, lnIntegral (Real.exp y) = y) ∧
    (∀ x : ℝ, 0 < x → Real.exp (lnIntegral x) = x) ∧
    (∀ x : ℝ, HasDerivAt Real.exp (Real.exp x) x) ∧
    Real.exp 0 = 1 ∧
    (∃! e : ℝ, 0 < e ∧ lnIntegral e = 1) ∧
    (∀ a x : ℝ, 0 < a → a ≠ 1 → 0 < x →
      Real.logb a x = lnIntegral x / lnIntegral a) := by
  -- Milestone 1: Right and left inverse identities.
  have h_right : ∀ y : ℝ, lnIntegral (Real.exp y) = y := by
    intro y
    rw [lnIntegral_eq_log (Real.exp y) (Real.exp_pos y), Real.log_exp]
  have h_left : ∀ x : ℝ, 0 < x → Real.exp (lnIntegral x) = x := by
    intro x hx
    rw [lnIntegral_eq_log x hx, Real.exp_log hx]
  -- Milestone 2: Self-derivative of exp and evaluation at 0.
  have h_deriv : ∀ x : ℝ, HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp
  have h_exp0 : Real.exp 0 = 1 := Real.exp_zero
  -- Milestone 3: Unique existence of Euler's number e = exp(1).
  have h_e : ∃! e : ℝ, 0 < e ∧ lnIntegral e = 1 := by
    refine ⟨Real.exp 1, ⟨Real.exp_pos 1, h_right 1⟩, ?_⟩
    intro y ⟨hy_pos, hy_ln⟩
    rw [← h_left y hy_pos, hy_ln]
  -- Milestone 4: Change-of-base formula with explicit domain guards.
  have h_logb : ∀ a x : ℝ, 0 < a → a ≠ 1 → 0 < x →
      Real.logb a x = lnIntegral x / lnIntegral a := by
    intro a x ha ha_ne hx
    have h_lna_ne : lnIntegral a ≠ 0 := by
      rw [lnIntegral_eq_log a ha]
      exact Real.log_ne_zero_of_pos_of_ne_one ha ha_ne
    have _ : lnIntegral a ≠ 0 := h_lna_ne
    rw [lnIntegral_eq_log x hx, lnIntegral_eq_log a ha]
    rfl
  exact ⟨h_right, h_left, h_deriv, h_exp0, h_e, h_logb⟩

/--
Certifies that the premises of the change-of-base identity in Theorem 5 are jointly
satisfiable with non-trivial base and argument.
-/
lemma theorem_5_witness :
    ∃ a x : ℝ,
      0 < a ∧ a ≠ 1 ∧ 0 < x ∧
      Real.logb a x = lnIntegral x / lnIntegral a := by
  refine ⟨2, 4, by norm_num, by norm_num, by norm_num, ?_⟩
  exact theorem_5_exp_and_change_of_base.2.2.2.2.2 2 4 (by norm_num) (by norm_num) (by norm_num)

end Theorem5

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.lnIntegral_eq_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lnIntegral_eq_log

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_1_ln_one_deriv_mono_concave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_1_ln_one_deriv_mono_concave

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_1_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_2_mul_homomorphism' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_2_mul_homomorphism

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_2_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_3_inv_div_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_3_inv_div_pow

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_3_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_3_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_4_limits_and_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_4_limits_and_bijection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_4_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_4_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_5_exp_and_change_of_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_5_exp_and_change_of_base

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3.theorem_5_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms theorem_5_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter3
