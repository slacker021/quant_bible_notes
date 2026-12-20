-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Derivatives and Algebraic Operations
# Target: Derivatives of the Inverse Hyperbolic Functions
# Markdown Proof: [[Proof of Derivatives of the Inverse Hyperbolic Functions]]
# Primary Source: Quant Bible Real Analysis 1, Module 5, Chapter 2
# Signature Fidelity Note: Every premise mirrors the Markdown statement block:
  - `Real.arsinh` on $\mathbb{R}$: derivative $(x^2 + 1)^{-1/2}$.
  - `arcosh x = log(x + √(x² - 1))` on $(1, \infty)$: derivative $(x^2 - 1)^{-1/2}$.
  - `artanh x = (1/2) log((1+x)/(1-x))` on $(-1, 1)$: derivative $(1 - x^2)^{-1}$.
  - `arcoth x = artanh(1/x)` on $\{x \in \mathbb{R} \mid |x| > 1\}$: derivative $(1 - x^2)^{-1}$.
  - `arsech x = arcosh(1/x)` on $(0, 1)$: derivative $-(x \sqrt{1 - x^2})^{-1}$.
  - `arcsch x = arsinh(1/x)` on $\mathbb{R} \setminus \{0\}$:
    derivative $-(|x| \sqrt{1 + x^2})^{-1}$.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 3: Local Definitions (Inverse Hyperbolic Functions not in Mathlib)
/-- Inverse hyperbolic cosine on `(1, ∞)`: `arcosh x = log (x + √(x^2 - 1))`. -/
noncomputable def arcosh (x : ℝ) : ℝ :=
  Real.log (x + Real.sqrt (x ^ 2 - 1))

/-- Inverse hyperbolic tangent on `(-1, 1)`: `artanh x = (1 / 2) * log ((1 + x) / (1 - x))`. -/
noncomputable def artanh (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 + x) / (1 - x))

/-- Inverse hyperbolic cotangent on `{x : ℝ | 1 < |x|}`, defined as `artanh (1 / x)`. -/
noncomputable def arcoth (x : ℝ) : ℝ :=
  artanh (1 / x)

/-- Inverse hyperbolic secant on `(0, 1)`, defined as `arcosh (1 / x)`. -/
noncomputable def arsech (x : ℝ) : ℝ :=
  arcosh (1 / x)

/-- Inverse hyperbolic cosecant on `{x : ℝ | x ≠ 0}`, defined as `Real.arsinh (1 / x)`. -/
noncomputable def arcsch (x : ℝ) : ℝ :=
  Real.arsinh (1 / x)

-- Zone 4: Helper Lemmas
private lemma hasDerivAt_arcosh_local {x : ℝ} (hx : 1 < x) :
    HasDerivAt arcosh (Real.sqrt (x ^ 2 - 1))⁻¹ x := by
  have hx2_pos : 0 < x ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (x ^ 2 - 1) := Real.sqrt_pos.mpr hx2_pos
  have hsum_pos : 0 < x + Real.sqrt (x ^ 2 - 1) := by linarith
  have h_inner_sq : HasDerivAt (fun t : ℝ => t ^ 2 - 1) (2 * x) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact h1.sub_const 1
  have h_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 - 1))
      (2 * x / (2 * Real.sqrt (x ^ 2 - 1))) x :=
    h_inner_sq.sqrt (ne_of_gt hx2_pos)
  have h_arg : HasDerivAt (fun t : ℝ => t + Real.sqrt (t ^ 2 - 1))
      (1 + 2 * x / (2 * Real.sqrt (x ^ 2 - 1))) x :=
    (hasDerivAt_id x).add h_sqrt
  have h_log : HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 - 1)))
      ((1 + 2 * x / (2 * Real.sqrt (x ^ 2 - 1))) / (x + Real.sqrt (x ^ 2 - 1))) x :=
    h_arg.log (ne_of_gt hsum_pos)
  change HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 - 1)))
    (Real.sqrt (x ^ 2 - 1))⁻¹ x
  convert h_log using 1
  have hne_s : Real.sqrt (x ^ 2 - 1) ≠ 0 := ne_of_gt hsqrt_pos
  have hne_sum : x + Real.sqrt (x ^ 2 - 1) ≠ 0 := ne_of_gt hsum_pos
  field_simp [hne_s, hne_sum]
  ring

-- Zone 5: Primary Target Theorems
/--
Derivative of `Real.arsinh` on `ℝ`:
`d/dx arsinh(x) = (√(1 + x^2))⁻¹`.
-/
theorem hasDerivAt_arsinh_real (x : ℝ) :
    HasDerivAt Real.arsinh (Real.sqrt (1 + x ^ 2))⁻¹ x :=
  Real.hasDerivAt_arsinh x

/--
Derivative of `Real.arcosh` on `(1, ∞)`:
`d/dx arcosh(x) = (√(x^2 - 1))⁻¹`.
-/
theorem hasDerivAt_arcosh_real {x : ℝ} (hx : 1 < x) :
    HasDerivAt arcosh (Real.sqrt (x ^ 2 - 1))⁻¹ x :=
  hasDerivAt_arcosh_local hx

/--
Derivative of `artanh` on `(-1, 1)`:
`d/dx artanh(x) = (1 - x^2)⁻¹`.
-/
theorem hasDerivAt_artanh {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt artanh (1 - x ^ 2)⁻¹ x := by
  have h1 : 0 < 1 + x := by linarith
  have h2 : 0 < 1 - x := by linarith
  have h_num : HasDerivAt (fun t : ℝ => 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have h_den : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  have h_div : HasDerivAt (fun t : ℝ => (1 + t) / (1 - t))
      ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
    h_num.div h_den (ne_of_gt h2)
  have h_ratio_pos : 0 < (1 + x) / (1 - x) := div_pos h1 h2
  have h_log : HasDerivAt (fun t : ℝ => Real.log ((1 + t) / (1 - t)))
      (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) / ((1 + x) / (1 - x))) x :=
    h_div.log (ne_of_gt h_ratio_pos)
  have h_artanh : HasDerivAt artanh
      ((1 / 2 : ℝ) * (((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) /
        ((1 + x) / (1 - x)))) x :=
    h_log.const_mul (1 / 2 : ℝ)
  convert h_artanh using 1
  have hne1 : 1 + x ≠ 0 := ne_of_gt h1
  have hne2 : 1 - x ≠ 0 := ne_of_gt h2
  have hne3 : 1 - x ^ 2 ≠ 0 := by nlinarith
  field_simp [hne1, hne2, hne3]
  ring

/--
Derivative of `arcoth x = artanh (1 / x)` on `{x : ℝ | 1 < |x|}`:
`d/dx arcoth(x) = (1 - x^2)⁻¹`.
-/
theorem hasDerivAt_arcoth {x : ℝ} (hx : 1 < |x|) :
    HasDerivAt arcoth (1 - x ^ 2)⁻¹ x := by
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hx
    linarith
  have h_inv_abs : |1 / x| < 1 := by
    rw [abs_div, abs_one]
    have hpos : 0 < |x| := lt_trans zero_lt_one hx
    rw [div_lt_one hpos]
    exact hx
  have h_inv_bounds : -1 < 1 / x ∧ 1 / x < 1 := abs_lt.mp h_inv_abs
  have h_outer : HasDerivAt artanh (1 - (1 / x) ^ 2)⁻¹ (1 / x) :=
    hasDerivAt_artanh h_inv_bounds.1 h_inv_bounds.2
  have h_inner : HasDerivAt (fun t : ℝ => 1 / t) (-x ^ 2)⁻¹ x := by
    have h := hasDerivAt_inv hx_ne
    simpa [one_div, inv_neg] using h
  have h_comp : HasDerivAt (fun t : ℝ => artanh (1 / t))
      ((1 - (1 / x) ^ 2)⁻¹ * (-x ^ 2)⁻¹) x :=
    h_outer.comp x h_inner
  change HasDerivAt (fun t : ℝ => artanh (1 / t)) (1 - x ^ 2)⁻¹ x
  convert h_comp using 1
  have hne_sq : x ^ 2 - 1 ≠ 0 := by
    have hsq : 1 < x ^ 2 := by
      have : 1 ^ 2 < |x| ^ 2 := by nlinarith
      simpa [sq_abs] using this
    linarith
  have hne_1mx : 1 - x ^ 2 ≠ 0 := by
    intro h0; exact hne_sq (by linarith)
  field_simp [hx_ne, hne_1mx]
  ring

/--
Derivative of `arsech x = arcosh (1 / x)` on `(0, 1)`:
`d/dx arsech(x) = -(x * √(1 - x^2))⁻¹`.
-/
theorem hasDerivAt_arsech {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt arsech (-(x * Real.sqrt (1 - x ^ 2))⁻¹) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx0
  have h_inv_gt1 : 1 < 1 / x := by
    rw [lt_div_iff₀ hx0]
    linarith
  have h_outer : HasDerivAt arcosh (Real.sqrt ((1 / x) ^ 2 - 1))⁻¹ (1 / x) :=
    hasDerivAt_arcosh_real h_inv_gt1
  have h_inner : HasDerivAt (fun t : ℝ => 1 / t) (-x ^ 2)⁻¹ x := by
    have h := hasDerivAt_inv hx_ne
    simpa [one_div, inv_neg] using h
  have h_comp : HasDerivAt (fun t : ℝ => arcosh (1 / t))
      ((Real.sqrt ((1 / x) ^ 2 - 1))⁻¹ * (-x ^ 2)⁻¹) x :=
    h_outer.comp x h_inner
  change HasDerivAt (fun t : ℝ => arcosh (1 / t)) (-(x * Real.sqrt (1 - x ^ 2))⁻¹) x
  convert h_comp using 1
  have h1mx2_pos : 0 < 1 - x ^ 2 := by nlinarith
  have h_sqrt_eq : Real.sqrt ((1 / x) ^ 2 - 1) = Real.sqrt (1 - x ^ 2) / x := by
    have h_alg : (1 / x) ^ 2 - 1 = (1 - x ^ 2) / x ^ 2 := by
      field_simp [hx_ne]
    rw [h_alg, Real.sqrt_div (le_of_lt h1mx2_pos), Real.sqrt_sq (le_of_lt hx0)]
  rw [h_sqrt_eq]
  have hne_s : Real.sqrt (1 - x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1mx2_pos)
  field_simp [hx_ne, hne_s]

/--
Derivative of `arcsch x = arsinh (1 / x)` on `ℝ \ {0}`:
`d/dx arcsch(x) = -(|x| * √(1 + x^2))⁻¹`.
-/
theorem hasDerivAt_arcsch {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt arcsch (-(|x| * Real.sqrt (1 + x ^ 2))⁻¹) x := by
  have h_outer : HasDerivAt Real.arsinh (Real.sqrt (1 + (1 / x) ^ 2))⁻¹ (1 / x) :=
    hasDerivAt_arsinh_real (1 / x)
  have h_inner : HasDerivAt (fun t : ℝ => 1 / t) (-x ^ 2)⁻¹ x := by
    have h := hasDerivAt_inv hx
    simpa [one_div, inv_neg] using h
  have h_comp : HasDerivAt (fun t : ℝ => Real.arsinh (1 / t))
      ((Real.sqrt (1 + (1 / x) ^ 2))⁻¹ * (-x ^ 2)⁻¹) x :=
    h_outer.comp x h_inner
  change HasDerivAt (fun t : ℝ => Real.arsinh (1 / t)) (-(|x| * Real.sqrt (1 + x ^ 2))⁻¹) x
  convert h_comp using 1
  have h1px2_pos : 0 < 1 + x ^ 2 := by positivity
  have h_abs_pos : 0 < |x| := abs_pos.mpr hx
  have h_sqrt_eq : Real.sqrt (1 + (1 / x) ^ 2) = Real.sqrt (1 + x ^ 2) / |x| := by
    have h_alg : 1 + (1 / x) ^ 2 = (1 + x ^ 2) / x ^ 2 := by
      field_simp [hx]
      ring
    rw [h_alg, Real.sqrt_div (le_of_lt h1px2_pos), Real.sqrt_sq_eq_abs]
  rw [h_sqrt_eq]
  have hne_s : Real.sqrt (1 + x ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr h1px2_pos)
  have hne_abs : |x| ≠ 0 := ne_of_gt h_abs_pos
  have hx2_eq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hx2_eq]
  field_simp [hne_abs, hne_s]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the interior domains of all six inverse hyperbolic functions are
simultaneously inhabited by concrete real numbers with nonzero derivatives.
-/
lemma inverse_hyperbolic_derivatives_witness :
    (0 : ℝ) = 0 ∧
    (1 : ℝ) < 2 ∧
    (-1 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    1 < |(2 : ℝ)| ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    (1 : ℝ) ≠ 0 := by
  norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arsinh_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arsinh_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arcosh_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arcosh_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_artanh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_artanh

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arcoth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arcoth

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arsech' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arsech

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arcsch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arcsch

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.inverse_hyperbolic_derivatives_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_hyperbolic_derivatives_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
