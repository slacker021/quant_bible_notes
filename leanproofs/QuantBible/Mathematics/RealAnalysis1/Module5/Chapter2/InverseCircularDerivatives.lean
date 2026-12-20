-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Derivatives and Algebraic Operations
# Target: Derivatives of the Inverse Circular Functions
# Markdown Proof: [[Proof of Derivatives of the Inverse Circular Functions]]
# Primary Source: Quant Bible Real Analysis 1, Module 5, Chapter 2
# Signature Fidelity Note: Every premise mirrors the Markdown statement block:
  `Real.arcsin` and `Real.arccos` are differentiated on the open interior domain `(-1, 1)`;
  `Real.arctan` and `arccot := fun x => π / 2 - Real.arctan x` are differentiated on all of `ℝ`;
  `arcsec := fun x => Real.arccos x⁻¹` and `arccsc := fun x => Real.arcsin x⁻¹` are
  differentiated on `{x : ℝ | 1 < |x|}`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 3: Definitions (arccot, arcsec, arccsc)
/-- Principal inverse cotangent: `arccot(x) = π/2 - arctan(x)`. -/
noncomputable def arccot (x : ℝ) : ℝ := Real.pi / 2 - Real.arctan x

/-- Principal inverse secant: `arcsec(x) = arccos(1/x)`. -/
noncomputable def arcsec (x : ℝ) : ℝ := Real.arccos x⁻¹

/-- Principal inverse cosecant: `arccsc(x) = arcsin(1/x)`. -/
noncomputable def arccsc (x : ℝ) : ℝ := Real.arcsin x⁻¹

-- Zone 4: Helper Lemma for |x| * √(x² - 1)
private lemma abs_mul_sqrt_sq_sub_one_eq {x : ℝ} (hx : 1 < |x|) :
    x ^ 2 * Real.sqrt (1 - x⁻¹ ^ 2) = |x| * Real.sqrt (x ^ 2 - 1) := by
  have hx_pos : 0 < |x| := lt_trans zero_lt_one hx
  have hx_ne : x ≠ 0 := abs_pos.mp hx_pos
  have hx_sq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have h_inner : x ^ 2 * (1 - x⁻¹ ^ 2) = x ^ 2 - 1 := by
    field_simp [hx_ne]
  have h_sqrt : |x| * Real.sqrt (1 - x⁻¹ ^ 2) = Real.sqrt (x ^ 2 - 1) := by
    calc |x| * Real.sqrt (1 - x⁻¹ ^ 2)
        = Real.sqrt (|x| ^ 2) * Real.sqrt (1 - x⁻¹ ^ 2) := by
          rw [Real.sqrt_sq (le_of_lt hx_pos)]
      _ = Real.sqrt (x ^ 2) * Real.sqrt (1 - x⁻¹ ^ 2) := by rw [← hx_sq]
      _ = Real.sqrt (x ^ 2 * (1 - x⁻¹ ^ 2)) := by
          rw [← Real.sqrt_mul (sq_nonneg x)]
      _ = Real.sqrt (x ^ 2 - 1) := by rw [h_inner]
  calc x ^ 2 * Real.sqrt (1 - x⁻¹ ^ 2)
      = |x| * (|x| * Real.sqrt (1 - x⁻¹ ^ 2)) := by
        rw [hx_sq]; ring
    _ = |x| * Real.sqrt (x ^ 2 - 1) := by rw [h_sqrt]

-- Zone 5: Primary Target Theorems (Atomic Premises)
/-- Derivative of `arcsin` on `(-1, 1)`. -/
theorem hasDerivAt_arcsin_proof {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x ^ 2)) x := by
  have h1 : x ≠ -1 := ne_of_gt hx.1
  have h2 : x ≠ 1 := ne_of_lt hx.2
  simpa using Real.hasDerivAt_arcsin h1 h2

/-- Derivative of `arccos` on `(-1, 1)`. -/
theorem hasDerivAt_arccos_proof {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - x ^ 2))) x := by
  have h1 : x ≠ -1 := ne_of_gt hx.1
  have h2 : x ≠ 1 := ne_of_lt hx.2
  simpa using Real.hasDerivAt_arccos h1 h2

/-- Derivative of `arctan` on `ℝ`. -/
theorem hasDerivAt_arctan_proof (x : ℝ) :
    HasDerivAt Real.arctan (1 / (1 + x ^ 2)) x := by
  simpa using Real.hasDerivAt_arctan x

/-- Derivative of `arccot(x) = π/2 - arctan(x)` on `ℝ`. -/
theorem hasDerivAt_arccot_proof (x : ℝ) :
    HasDerivAt arccot (-(1 / (1 + x ^ 2))) x := by
  have h := (hasDerivAt_const x (Real.pi / 2)).sub (hasDerivAt_arctan_proof x)
  rw [zero_sub] at h
  exact h

/-- Derivative of `arcsec(x) = arccos(1/x)` on `{x : ℝ | 1 < |x|}`. -/
theorem hasDerivAt_arcsec_proof {x : ℝ} (hx : 1 < |x|) :
    HasDerivAt arcsec (1 / (|x| * Real.sqrt (x ^ 2 - 1))) x := by
  have hx_ne : x ≠ 0 := abs_pos.mp (lt_trans zero_lt_one hx)
  have h_inv_lt : |x⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hx
  have h_mem : x⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp h_inv_lt
  have h_outer : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - x⁻¹ ^ 2))) x⁻¹ :=
    hasDerivAt_arccos_proof h_mem
  have h_inner : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x :=
    hasDerivAt_inv hx_ne
  have h_comp : HasDerivAt arcsec (-(1 / Real.sqrt (1 - x⁻¹ ^ 2)) * -(x ^ 2)⁻¹) x := by
    change HasDerivAt (Real.arccos ∘ fun y : ℝ => y⁻¹) _ x
    exact h_outer.comp x h_inner
  have h_alg : -(1 / Real.sqrt (1 - x⁻¹ ^ 2)) * -(x ^ 2)⁻¹ =
      1 / (|x| * Real.sqrt (x ^ 2 - 1)) := by
    have h_eq := abs_mul_sqrt_sq_sub_one_eq hx
    calc -(1 / Real.sqrt (1 - x⁻¹ ^ 2)) * -(x ^ 2)⁻¹
        = 1 / (x ^ 2 * Real.sqrt (1 - x⁻¹ ^ 2)) := by ring
      _ = 1 / (|x| * Real.sqrt (x ^ 2 - 1)) := by rw [h_eq]
  rw [h_alg] at h_comp
  exact h_comp

/-- Derivative of `arccsc(x) = arcsin(1/x)` on `{x : ℝ | 1 < |x|}`. -/
theorem hasDerivAt_arccsc_proof {x : ℝ} (hx : 1 < |x|) :
    HasDerivAt arccsc (-(1 / (|x| * Real.sqrt (x ^ 2 - 1)))) x := by
  have hx_ne : x ≠ 0 := abs_pos.mp (lt_trans zero_lt_one hx)
  have h_inv_lt : |x⁻¹| < 1 := by
    rw [abs_inv]
    exact inv_lt_one_of_one_lt₀ hx
  have h_mem : x⁻¹ ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp h_inv_lt
  have h_outer : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - x⁻¹ ^ 2)) x⁻¹ :=
    hasDerivAt_arcsin_proof h_mem
  have h_inner : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x :=
    hasDerivAt_inv hx_ne
  have h_comp : HasDerivAt arccsc ((1 / Real.sqrt (1 - x⁻¹ ^ 2)) * -(x ^ 2)⁻¹) x := by
    change HasDerivAt (Real.arcsin ∘ fun y : ℝ => y⁻¹) _ x
    exact h_outer.comp x h_inner
  have h_alg : (1 / Real.sqrt (1 - x⁻¹ ^ 2)) * -(x ^ 2)⁻¹ =
      -(1 / (|x| * Real.sqrt (x ^ 2 - 1))) := by
    have h_eq := abs_mul_sqrt_sq_sub_one_eq hx
    calc (1 / Real.sqrt (1 - x⁻¹ ^ 2)) * -(x ^ 2)⁻¹
        = -(1 / (x ^ 2 * Real.sqrt (1 - x⁻¹ ^ 2))) := by ring
      _ = -(1 / (|x| * Real.sqrt (x ^ 2 - 1))) := by rw [h_eq]
  rw [h_alg] at h_comp
  exact h_comp

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the interior domains are jointly inhabited by concrete non-trivial points
(`x = 0` for `arcsin`/`arccos`/`arctan`/`arccot`, `x = 2` for `arcsec`/`arccsc`)
and records the exact derivative values at those points.
-/
lemma inverse_circular_derivatives_witness :
    HasDerivAt Real.arcsin 1 0 ∧
    HasDerivAt Real.arccos (-1) 0 ∧
    HasDerivAt Real.arctan 1 0 ∧
    HasDerivAt arccot (-1) 0 ∧
    HasDerivAt arcsec (1 / (2 * Real.sqrt 3)) 2 ∧
    HasDerivAt arccsc (-(1 / (2 * Real.sqrt 3))) 2 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by norm_num
  have h2 : (1 : ℝ) < |(2 : ℝ)| := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hasDerivAt_arcsin_proof h0
  · simpa using hasDerivAt_arccos_proof h0
  · simpa using hasDerivAt_arctan_proof 0
  · simpa using hasDerivAt_arccot_proof 0
  · simpa [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] using hasDerivAt_arcsec_proof h2
  · simpa [show (2 : ℝ) ^ 2 - 1 = 3 by norm_num] using hasDerivAt_arccsc_proof h2

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arcsin_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arcsin_proof

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arccos_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arccos_proof

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arctan_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arctan_proof

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arccot_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arccot_proof

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arcsec_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arcsec_proof

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_arccsc_proof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_arccsc_proof

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.inverse_circular_derivatives_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inverse_circular_derivatives_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
