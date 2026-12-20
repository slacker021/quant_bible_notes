-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Sign

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Curve Sketching and Differential Analysis
# Target: Differential Curvature and Geometric Osculation of Planar Curves
# Markdown Proof: [[Proof of Differential Curvature and Geometric Osculation of Planar Curves]]
# Signature Fidelity Note: For a planar graph `y = f(x)` with `f : ℝ → ℝ`, the tangent
  angle is `tangentAngle f x = Real.arctan (deriv f x)`, the signed curvature is
  `signedCurvature f x = deriv (tangentAngle f) x / Real.sqrt (1 + (deriv f x) ^ 2)`,
  and the radius of curvature is `radiusOfCurvature f x = |signedCurvature f x|⁻¹`.
  Assuming `DifferentiableAt ℝ (deriv f) x`, the chain rule yields the explicit formula
  `signedCurvature f x = deriv (deriv f) x / (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ)`,
  strict positivity of the denominator gives `Real.sign (signedCurvature f x) =
  Real.sign (deriv (deriv f) x)`, and `deriv (deriv f) x ≠ 0` ensures
  `0 < radiusOfCurvature f x` and `|signedCurvature f x| * radiusOfCurvature f x = 1`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 3: Supporting Definitions
/-- Tangent angle `φ(x) = arctan (f'(x))` of the planar graph `y = f(x)`. -/
noncomputable def tangentAngle (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.arctan (deriv f x)

/-- Signed curvature `k(x) = φ'(x) / √(1 + f'(x)^2)` of the planar graph `y = f(x)`. -/
noncomputable def signedCurvature (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv (tangentAngle f) x / Real.sqrt (1 + (deriv f x) ^ 2)

/-- Radius of curvature `R(x) = |k(x)|⁻¹` of the planar graph `y = f(x)`. -/
noncomputable def radiusOfCurvature (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  |signedCurvature f x|⁻¹

-- Zone 4: Helper Lemmas
private lemma one_add_sq_pos (y : ℝ) : 0 < 1 + y ^ 2 := by
  positivity

private lemma sqrt_mul_self_eq_rpow_three_halves {a : ℝ} (ha : 0 < a) :
    a * Real.sqrt a = a ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  have h : a ^ (1 : ℝ) * a ^ (1 / 2 : ℝ) = a ^ ((1 : ℝ) + 1 / 2) :=
    (Real.rpow_add ha 1 (1 / 2)).symm
  rw [Real.rpow_one] at h
  rw [h]
  norm_num

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Derivative of the tangent angle: if `f'` is differentiable at `x`, then
`φ'(x) = f''(x) / (1 + f'(x)^2)`.
-/
theorem hasDerivAt_tangentAngle
    (f : ℝ → ℝ)
    (x : ℝ)
    (hdiff2 : DifferentiableAt ℝ (deriv f) x) :
    HasDerivAt (tangentAngle f) (deriv (deriv f) x / (1 + (deriv f x) ^ 2)) x := by
  have h := (Real.hasDerivAt_arctan (deriv f x)).comp x hdiff2.hasDerivAt
  have hfun : (Real.arctan ∘ deriv f) = tangentAngle f := rfl
  rw [hfun] at h
  convert h using 1
  ring

/--
Explicit differential formula for the signed curvature:
if `f'` is differentiable at `x`, then
`k(x) = φ'(x) / √(1 + f'(x)^2) = f''(x) / (1 + f'(x)^2)^(3/2)`.
-/
theorem signedCurvature_eq
    (f : ℝ → ℝ)
    (x : ℝ)
    (hdiff2 : DifferentiableAt ℝ (deriv f) x) :
    signedCurvature f x =
      deriv (deriv f) x / (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ) := by
  unfold signedCurvature
  rw [(hasDerivAt_tangentAngle f x hdiff2).deriv]
  rw [div_div]
  rw [sqrt_mul_self_eq_rpow_three_halves (one_add_sq_pos (deriv f x))]

/--
Sign preservation for signed curvature:
if `f'` is differentiable at `x`, then `sgn(k(x)) = sgn(f''(x))`.
-/
theorem sign_signedCurvature
    (f : ℝ → ℝ)
    (x : ℝ)
    (hdiff2 : DifferentiableAt ℝ (deriv f) x) :
    Real.sign (signedCurvature f x) = Real.sign (deriv (deriv f) x) := by
  rw [signedCurvature_eq f x hdiff2]
  have hden : 0 < (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (one_add_sq_pos (deriv f x)) (3 / 2 : ℝ)
  rcases lt_trichotomy (deriv (deriv f) x) 0 with hneg | hzero | hpos
  · have hkn : deriv (deriv f) x / (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ) < 0 :=
      div_neg_of_neg_of_pos hneg hden
    rw [Real.sign_of_neg hkn, Real.sign_of_neg hneg]
  · simp [hzero]
  · have hkp : 0 < deriv (deriv f) x / (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ) :=
      div_pos hpos hden
    rw [Real.sign_of_pos hkp, Real.sign_of_pos hpos]

/--
Radius of curvature properties when `f''(x) ≠ 0`:
`R(x) = |k(x)|⁻¹` is strictly positive, equals `(1 + f'(x)^2)^(3/2) / |f''(x)|`,
and satisfies `|k(x)| * R(x) = 1`.
-/
theorem radiusOfCurvature_eq_and_pos
    (f : ℝ → ℝ)
    (x : ℝ)
    (hdiff2 : DifferentiableAt ℝ (deriv f) x)
    (hne : deriv (deriv f) x ≠ 0) :
    radiusOfCurvature f x =
        (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ) / |deriv (deriv f) x| ∧
      0 < radiusOfCurvature f x ∧
      |signedCurvature f x| * radiusOfCurvature f x = 1 := by
  have hden : 0 < (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (one_add_sq_pos (deriv f x)) (3 / 2 : ℝ)
  have hk_eq : signedCurvature f x =
      deriv (deriv f) x / (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ) :=
    signedCurvature_eq f x hdiff2
  have hk_ne : signedCurvature f x ≠ 0 := by
    rw [hk_eq]
    exact div_ne_zero hne (ne_of_gt hden)
  have hR_eq : radiusOfCurvature f x =
      (1 + (deriv f x) ^ 2) ^ (3 / 2 : ℝ) / |deriv (deriv f) x| := by
    unfold radiusOfCurvature
    rw [hk_eq, abs_div, abs_of_pos hden, inv_div]
  refine ⟨hR_eq, ?_, ?_⟩
  · unfold radiusOfCurvature
    exact inv_pos.mpr (abs_pos.mpr hk_ne)
  · unfold radiusOfCurvature
    exact mul_inv_cancel₀ (abs_ne_zero.mpr hk_ne)

-- Zone 6: Non-Vacuity Witness
/--
Non-vacuity witness: the unit parabola `f(x) = x^2` at `x = 0` has
`f'(0) = 0`, `f''(0) = 2 ≠ 0`, `k(0) = 2`, `R(0) = 1/2`, and `sgn(k(0)) = sgn(f''(0)) = 1`.
-/
example :
    ∃ (f : ℝ → ℝ) (x : ℝ),
      DifferentiableAt ℝ (deriv f) x ∧
      deriv (deriv f) x ≠ 0 ∧
      signedCurvature f x = 2 ∧
      radiusOfCurvature f x = (1 / 2 : ℝ) ∧
      Real.sign (signedCurvature f x) = Real.sign (deriv (deriv f) x) := by
  let f : ℝ → ℝ := fun t => t ^ 2
  have hd1 : deriv f = fun t => 2 * t := by
    ext t; simp [f]
  have hdiff2 : DifferentiableAt ℝ (deriv f) 0 := by
    rw [hd1]
    exact differentiableAt_id.const_mul 2
  have hd2 : deriv (deriv f) 0 = 2 := by
    rw [hd1]; simp
  have hne : deriv (deriv f) 0 ≠ 0 := by
    rw [hd2]; norm_num
  have hk : signedCurvature f 0 = 2 := by
    rw [signedCurvature_eq f 0 hdiff2, hd2, hd1]
    norm_num
  have hR : radiusOfCurvature f 0 = (1 / 2 : ℝ) := by
    unfold radiusOfCurvature
    rw [hk]
    norm_num
  refine ⟨f, 0, hdiff2, hne, hk, hR, sign_signedCurvature f 0 hdiff2⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.signedCurvature_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms signedCurvature_eq

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.sign_signedCurvature' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sign_signedCurvature

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.radiusOfCurvature_eq_and_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms radiusOfCurvature_eq_and_pos

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
