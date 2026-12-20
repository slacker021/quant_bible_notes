-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - The Algebra of Derivatives
# Target: Theorem: Derivatives of the Six Hyperbolic Functions
# Markdown Proof: [[Proof of Derivatives of the Six Hyperbolic Functions]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Chapter 5 & Chapter 8 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `x : ℝ` is the point of differentiation. For `sinh`, `cosh`, `tanh`, and `sech`
  no domain restriction is required (`cosh x > 0` for all `x : ℝ`). For `coth` and
  `csch`, the premise `hx : x ≠ 0` ensures `sinh x ≠ 0`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 3: Supporting Definitions
/-- Hyperbolic cotangent `coth x = cosh x / sinh x`. -/
noncomputable def coth (x : ℝ) : ℝ := Real.cosh x / Real.sinh x

/-- Hyperbolic secant `sech x = 1 / cosh x`. -/
noncomputable def sech (x : ℝ) : ℝ := 1 / Real.cosh x

/-- Hyperbolic cosecant `csch x = 1 / sinh x`. -/
noncomputable def csch (x : ℝ) : ℝ := 1 / Real.sinh x

-- Zone 4: Helper Lemmas
private lemma sinh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  intro h
  exact hx (Real.sinh_eq_zero.mp h)

private lemma cosh_ne_zero (x : ℝ) : Real.cosh x ≠ 0 :=
  (Real.cosh_pos x).ne'

-- Zone 5: Primary Target Theorems
/-- Derivative of `sinh`: `d/dx (sinh x) = cosh x`. -/
theorem hasDerivAt_sinh (x : ℝ) :
    HasDerivAt Real.sinh (Real.cosh x) x :=
  Real.hasDerivAt_sinh x

/-- Derivative of `cosh`: `d/dx (cosh x) = sinh x`. -/
theorem hasDerivAt_cosh (x : ℝ) :
    HasDerivAt Real.cosh (Real.sinh x) x :=
  Real.hasDerivAt_cosh x

/-- Derivative of `tanh`: `d/dx (tanh x) = sech² x = 1 / cosh² x`. -/
theorem hasDerivAt_tanh (x : ℝ) :
    HasDerivAt Real.tanh ((sech x) ^ 2) x := by
  have h : HasDerivAt (fun t => Real.sinh t / Real.cosh t)
      ((Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / (Real.cosh x) ^ 2) x :=
    (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (cosh_ne_zero x)
  have h_eq : (fun t => Real.sinh t / Real.cosh t) = Real.tanh := by
    ext t
    exact (Real.tanh_eq_sinh_div_cosh t).symm
  rw [h_eq] at h
  have h_val :
      (Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x) / (Real.cosh x) ^ 2 =
        (sech x) ^ 2 := by
    unfold sech
    have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hnum : Real.cosh x * Real.cosh x - Real.sinh x * Real.sinh x = 1 := by
      linarith [sq (Real.cosh x), sq (Real.sinh x), hid]
    rw [hnum, one_div_pow]
  rw [h_val] at h
  exact h

/-- Derivative of `coth` for `x ≠ 0`: `d/dx (coth x) = -csch² x`. -/
theorem hasDerivAt_coth {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt coth (-(csch x) ^ 2) x := by
  have hs : Real.sinh x ≠ 0 := sinh_ne_zero_of_ne_zero hx
  have h : HasDerivAt (fun t => Real.cosh t / Real.sinh t)
      ((Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x) / (Real.sinh x) ^ 2) x :=
    (Real.hasDerivAt_cosh x).div (Real.hasDerivAt_sinh x) hs
  have h_val :
      (Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x) / (Real.sinh x) ^ 2 =
        -(csch x) ^ 2 := by
    unfold csch
    have hid : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
    have hnum : Real.sinh x * Real.sinh x - Real.cosh x * Real.cosh x = -1 := by
      linarith [sq (Real.cosh x), sq (Real.sinh x), hid]
    rw [hnum, one_div_pow, neg_div]
  rw [h_val] at h
  exact h

/-- Derivative of `sech`: `d/dx (sech x) = -sech x * tanh x`. -/
theorem hasDerivAt_sech (x : ℝ) :
    HasDerivAt sech (-sech x * Real.tanh x) x := by
  have hc : Real.cosh x ≠ 0 := cosh_ne_zero x
  have h : HasDerivAt (fun t => (1 : ℝ) / Real.cosh t)
      ((0 * Real.cosh x - 1 * Real.sinh x) / (Real.cosh x) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div (Real.hasDerivAt_cosh x) hc
  have h_val :
      (0 * Real.cosh x - 1 * Real.sinh x) / (Real.cosh x) ^ 2 =
        -sech x * Real.tanh x := by
    unfold sech
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hc]
    ring
  rw [h_val] at h
  exact h

/-- Derivative of `csch` for `x ≠ 0`: `d/dx (csch x) = -csch x * coth x`. -/
theorem hasDerivAt_csch {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt csch (-csch x * coth x) x := by
  have hs : Real.sinh x ≠ 0 := sinh_ne_zero_of_ne_zero hx
  have h : HasDerivAt (fun t => (1 : ℝ) / Real.sinh t)
      ((0 * Real.sinh x - 1 * Real.cosh x) / (Real.sinh x) ^ 2) x :=
    (hasDerivAt_const x (1 : ℝ)).div (Real.hasDerivAt_sinh x) hs
  have h_val :
      (0 * Real.sinh x - 1 * Real.cosh x) / (Real.sinh x) ^ 2 =
        -csch x * coth x := by
    unfold csch coth
    field_simp [hs]
    ring
  rw [h_val] at h
  exact h

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all six hyperbolic derivative theorems are jointly applicable at
a concrete nonzero point `x = 1`.
-/
lemma hyperbolic_derivatives_witness :
    ∃ x : ℝ,
      x ≠ 0 ∧
      HasDerivAt Real.sinh (Real.cosh x) x ∧
      HasDerivAt Real.cosh (Real.sinh x) x ∧
      HasDerivAt Real.tanh ((sech x) ^ 2) x ∧
      HasDerivAt coth (-(csch x) ^ 2) x ∧
      HasDerivAt sech (-sech x * Real.tanh x) x ∧
      HasDerivAt csch (-csch x * coth x) x := by
  refine ⟨1, by norm_num, hasDerivAt_sinh 1, hasDerivAt_cosh 1, hasDerivAt_tanh 1,
    hasDerivAt_coth (by norm_num), hasDerivAt_sech 1, hasDerivAt_csch (by norm_num)⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_sinh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sinh

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_cosh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cosh

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_tanh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_tanh

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_coth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_coth

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_sech' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sech

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hasDerivAt_csch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_csch

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.hyperbolic_derivatives_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hyperbolic_derivatives_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
