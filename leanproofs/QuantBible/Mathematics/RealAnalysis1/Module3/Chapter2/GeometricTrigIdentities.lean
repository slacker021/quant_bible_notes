-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 2 - Continuity and Elementary Functions
# Target: Theorem: Fundamental Geometric Identities of Trigonometry
# Markdown Proof: [[Proof of Fundamental Geometric Trigonometric Identities]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2

-- Zone 3: Individual Identities Mirroring the Markdown Proof

/--
Theorem 1 (Pythagorean Identity): For every real number `x : ℝ`,
`cos x ^ 2 + sin x ^ 2 = 1`.
-/
theorem pythagorean_identity (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 :=
  Real.cos_sq_add_sin_sq x

/--
Theorem 2 (Tangent-Secant Identity): For every real number `x : ℝ` with
`Real.cos x ≠ 0`, `1 + Real.tan x ^ 2 = (1 / Real.cos x) ^ 2`.
-/
theorem tan_sq_add_one_eq_sec_sq {x : ℝ} (hcos : Real.cos x ≠ 0) :
    1 + Real.tan x ^ 2 = (1 / Real.cos x) ^ 2 := by
  have hcos_sq : Real.cos x ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  rw [Real.tan_eq_sin_div_cos]
  have h := congrArg (fun t => t / Real.cos x ^ 2) (Real.cos_sq_add_sin_sq x)
  field_simp [hcos, hcos_sq] at h ⊢
  linarith [Real.cos_sq_add_sin_sq x]

/--
Theorem 3a (Cosine Evenness): For every real number `x : ℝ`,
`Real.cos (-x) = Real.cos x`.
-/
theorem cos_neg_eq (x : ℝ) : Real.cos (-x) = Real.cos x :=
  Real.cos_neg x

/--
Theorem 3b (Sine Oddness): For every real number `x : ℝ`,
`Real.sin (-x) = -Real.sin x`.
-/
theorem sin_neg_eq (x : ℝ) : Real.sin (-x) = -Real.sin x :=
  Real.sin_neg x

/--
Theorem 3c (Tangent Oddness): For every real number `x : ℝ` with
`Real.cos x ≠ 0`, `Real.tan (-x) = -Real.tan x`.
-/
theorem tan_neg_eq_neg_tan {x : ℝ} (hcos : Real.cos x ≠ 0) :
    Real.tan (-x) = -Real.tan x := by
  have hcos_neg : Real.cos (-x) ≠ 0 := by rwa [Real.cos_neg]
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_neg, Real.cos_neg]
  field_simp [hcos, hcos_neg]

-- Zone 5: Primary Target Theorem

/--
Theorem (Fundamental Geometric Identities of Trigonometry):
For any `x : ℝ`:
1. `cos x ^ 2 + sin x ^ 2 = 1`;
2. if `cos x ≠ 0`, then `1 + tan x ^ 2 = (1 / cos x) ^ 2`;
3. `cos (-x) = cos x`, `sin (-x) = -sin x`, and if `cos x ≠ 0`, then `tan (-x) = -tan x`.
-/
theorem fundamental_geometric_trig_identities (x : ℝ) :
    (Real.cos x ^ 2 + Real.sin x ^ 2 = 1) ∧
    (Real.cos x ≠ 0 → 1 + Real.tan x ^ 2 = (1 / Real.cos x) ^ 2) ∧
    (Real.cos (-x) = Real.cos x ∧ Real.sin (-x) = -Real.sin x ∧
      (Real.cos x ≠ 0 → Real.tan (-x) = -Real.tan x)) :=
  ⟨pythagorean_identity x,
   fun hcos => tan_sq_add_one_eq_sec_sq hcos,
   ⟨cos_neg_eq x, sin_neg_eq x, fun hcos => tan_neg_eq_neg_tan hcos⟩⟩

-- Zone 6: Non-Vacuity Witness and Guarded Axiom Inspection

/--
Non-vacuity witness at `x = π / 4`, where `cos (π / 4) ≠ 0` and all three
identities apply simultaneously.
-/
example :
    Real.cos (Real.pi / 4) ≠ 0 ∧
    (Real.cos (Real.pi / 4) ^ 2 + Real.sin (Real.pi / 4) ^ 2 = 1) ∧
    (1 + Real.tan (Real.pi / 4) ^ 2 = (1 / Real.cos (Real.pi / 4)) ^ 2) ∧
    (Real.cos (-(Real.pi / 4)) = Real.cos (Real.pi / 4) ∧
      Real.sin (-(Real.pi / 4)) = -Real.sin (Real.pi / 4) ∧
      Real.tan (-(Real.pi / 4)) = -Real.tan (Real.pi / 4)) := by
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by
    rw [Real.cos_pi_div_four]
    positivity
  have h := fundamental_geometric_trig_identities (Real.pi / 4)
  exact ⟨hcos, h.1, h.2.1 hcos, h.2.2.1, h.2.2.2.1, h.2.2.2.2 hcos⟩

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2.fundamental_geometric_trig_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fundamental_geometric_trig_identities

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter2
