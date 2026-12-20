-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 5 - Analytic Functions and Complex Exponential
# Target: Theorem: Euler's Formula and Group Homomorphism of Exp
# Markdown Proof: [[Proof of Euler's Formula and Group Homomorphism of Exp]]
# Signature Fidelity Note: Every statement mirrors the Markdown proof 1-to-1:
  - Proposition 1 (`eulers_formula`): For all `θ : ℝ`,
    `Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)`.
  - Proposition 2 (`exp_add_homomorphism`, `exp_zero_eq_one`, `exp_ne_zero_of_complex`,
    `exp_inv_eq_exp_neg`, `expHom`, `exp_polar_decomposition`):
    `exp` satisfies `exp (z₁ + z₂) = exp z₁ * exp z₂`, `exp 0 = 1`, `exp z ≠ 0`,
    `(exp z)⁻¹ = exp (-z)`, defines a group homomorphism `Multiplicative ℂ →* ℂˣ`,
    and yields `exp (x + I * y) = exp x * (cos y + I * sin y)` for all `x y : ℝ`.
  Additional Lean-only technical typeclasses: `Multiplicative ℂ` and `ℂˣ` represent the
  additive group `(ℂ, +)` and multiplicative group `(ℂˣ, ·)` in Mathlib's `MonoidHom` API.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5

-- Zone 3: Group Homomorphism Definition
/-- The complex exponential as a group homomorphism from `(ℂ, +)` to `(ℂˣ, ·)`. -/
noncomputable def expHom : Multiplicative ℂ →* ℂˣ where
  toFun z := Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero z.toAdd)
  map_one' := by
    ext
    exact Complex.exp_zero
  map_mul' z₁ z₂ := by
    ext
    exact Complex.exp_add z₁.toAdd z₂.toAdd

-- Zone 4: Helper Lemmas
private lemma exp_add_zero_mul (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

-- Zone 5: Primary Theorems
/-- **Proposition 1 (Euler's Formula):**
For every real number `θ`, `exp (i θ) = cos θ + i sin θ`. -/
theorem eulers_formula (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  ring

/-- **Proposition 2a (Functional Equation):**
`exp (z₁ + z₂) = exp z₁ * exp z₂` for all `z₁, z₂ ∈ ℂ`. -/
theorem exp_add_homomorphism (z₁ z₂ : ℂ) :
    Complex.exp (z₁ + z₂) = Complex.exp z₁ * Complex.exp z₂ :=
  Complex.exp_add z₁ z₂

/-- **Proposition 2b (Identity Mapping):**
`exp 0 = 1`. -/
theorem exp_zero_eq_one : Complex.exp 0 = 1 :=
  Complex.exp_zero

/-- **Proposition 2c (Non-vanishing):**
`exp z ≠ 0` for every `z ∈ ℂ`. -/
theorem exp_ne_zero_of_complex (z : ℂ) : Complex.exp z ≠ 0 := by
  intro hz
  have h1 : Complex.exp z * Complex.exp (-z) = 1 := exp_add_zero_mul z
  rw [hz, zero_mul] at h1
  exact zero_ne_one h1

/-- **Proposition 2d (Inverse Formula):**
`(exp z)⁻¹ = exp (-z)` for every `z ∈ ℂ`. -/
theorem exp_inv_eq_exp_neg (z : ℂ) : (Complex.exp z)⁻¹ = Complex.exp (-z) :=
  Complex.exp_neg z |>.symm

/-- **Proposition 2e (Polar Decomposition):**
For all `x, y : ℝ`, `exp (x + i y) = e^x (cos y + i sin y)`. -/
theorem exp_polar_decomposition (x y : ℝ) :
    Complex.exp ((x : ℂ) + Complex.I * (y : ℂ)) =
      (Real.exp x : ℂ) * ((Real.cos y : ℂ) + Complex.I * (Real.sin y : ℂ)) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, eulers_formula y]

-- Zone 6: Non-Vacuity Witness (Euler's Identity at θ = π)
/-- Non-vacuity witness: evaluating Euler's formula at `θ = π` gives `exp (i π) = -1`. -/
lemma eulers_formula_witness_pi :
    Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [eulers_formula, Real.cos_pi, Real.sin_pi]
  simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.eulers_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eulers_formula

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.exp_ne_zero_of_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_ne_zero_of_complex

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.exp_polar_decomposition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_polar_decomposition

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.expHom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expHom

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5
