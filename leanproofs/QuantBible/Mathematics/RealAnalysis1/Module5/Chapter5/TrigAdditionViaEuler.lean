/-
QuantBible — Lean 4 Formalization
Module 5 / Chapter 5: Trigonometric Addition Formulas via Euler's Homomorphism
Backlink: [[Proof of Trigonometric Addition Formulas via Euler's Homomorphism]]
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Trigonometric Addition Formulas via Euler's Homomorphism

Formalizes `cos (z + w)`, `sin (z + w)`, the corresponding difference formulas,
and the Pythagorean identity `cos z ^ 2 + sin z ^ 2 = 1` over `ℂ` via Euler's
homomorphism `θ ↦ exp (θ * I)`.
-/

-- Zone 1: Namespace & Module Documentation
namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TrigAdditionViaEuler

open Complex

-- Zone 2: Definitions (Euler's formula expressions for complex cosine and sine)
/-- The exponential-angle map `θ ↦ exp (θ * I)` on `ℂ`. -/
noncomputable def eulerExp (z : ℂ) : ℂ := exp (z * I)

/-- Complex cosine expressed via Euler's homomorphism. -/
noncomputable def eulerCos (z : ℂ) : ℂ := (eulerExp z + eulerExp (-z)) / 2

/-- Complex sine expressed via Euler's homomorphism. -/
noncomputable def eulerSin (z : ℂ) : ℂ := (eulerExp z - eulerExp (-z)) / (2 * I)

-- Zone 3: Helper Lemmas (Homomorphism property & bridge to `Complex.cos` / `Complex.sin`)
lemma eulerExp_add (z w : ℂ) : eulerExp (z + w) = eulerExp z * eulerExp w := by
  simp [eulerExp, add_mul, exp_add]

lemma eulerExp_zero : eulerExp 0 = 1 := by
  simp [eulerExp]

lemma eulerExp_mul_neg (z : ℂ) : eulerExp z * eulerExp (-z) = 1 := by
  rw [← eulerExp_add, add_neg_cancel, eulerExp_zero]

lemma eulerCos_eq_cos (z : ℂ) : eulerCos z = cos z := by
  simp [eulerCos, eulerExp, cos]

lemma eulerSin_eq_sin (z : ℂ) : eulerSin z = sin z := by
  simp only [eulerSin, eulerExp, sin, neg_mul]
  field_simp [I_ne_zero]
  rw [I_sq]
  ring

-- Zone 4: Main Theorems (Addition, Difference, and Pythagorean Identity over `ℂ`)
/-- Addition formula for cosine over `ℂ` via Euler's homomorphism. -/
theorem cos_add_via_euler (z w : ℂ) :
    cos (z + w) = cos z * cos w - sin z * sin w := by
  rw [← eulerCos_eq_cos, ← eulerCos_eq_cos, ← eulerCos_eq_cos,
      ← eulerSin_eq_sin, ← eulerSin_eq_sin]
  simp only [eulerCos, eulerSin, eulerExp_add, neg_add]
  have hI : I ^ 2 = -1 := I_sq
  have hI_ne : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp [hI_ne]
  linear_combination (eulerExp z - eulerExp (-z)) * (eulerExp w - eulerExp (-w)) * hI

/-- Addition formula for sine over `ℂ` via Euler's homomorphism. -/
theorem sin_add_via_euler (z w : ℂ) :
    sin (z + w) = sin z * cos w + cos z * sin w := by
  rw [← eulerSin_eq_sin, ← eulerSin_eq_sin, ← eulerSin_eq_sin,
      ← eulerCos_eq_cos, ← eulerCos_eq_cos]
  simp only [eulerCos, eulerSin, eulerExp_add, neg_add]
  have hI_ne : (I : ℂ) ≠ 0 := I_ne_zero
  field_simp [hI_ne]
  ring

/-- Difference formula for cosine over `ℂ`. -/
theorem cos_sub_via_euler (z w : ℂ) :
    cos (z - w) = cos z * cos w + sin z * sin w := by
  rw [sub_eq_add_neg, cos_add_via_euler, cos_neg, sin_neg]
  ring

/-- Difference formula for sine over `ℂ`. -/
theorem sin_sub_via_euler (z w : ℂ) :
    sin (z - w) = sin z * cos w - cos z * sin w := by
  rw [sub_eq_add_neg, sin_add_via_euler, cos_neg, sin_neg]
  ring

/-- Pythagorean identity `cos^2 z + sin^2 z = 1` over `ℂ` via Euler's homomorphism. -/
theorem cos_sq_add_sin_sq_via_euler (z : ℂ) :
    cos z ^ 2 + sin z ^ 2 = 1 := by
  have h := cos_sub_via_euler z z
  rw [sub_self, cos_zero] at h
  linear_combination -h

-- Zone 5: Corollaries (Exact match with Mathlib's `Complex` identities)
theorem cos_add_eq_mathlib (z w : ℂ) :
    cos (z + w) = cos z * cos w - sin z * sin w :=
  Complex.cos_add z w

theorem sin_add_eq_mathlib (z w : ℂ) :
    sin (z + w) = sin z * cos w + cos z * sin w :=
  Complex.sin_add z w

-- Zone 6: Non-Vacuity Witness
/-- Non-vacuity witness instantiating the addition formula at `z = 0, w = 0`. -/
example : cos (0 + 0 : ℂ) = cos 0 * cos 0 - sin 0 * sin 0 ∧
    sin (0 + 0 : ℂ) = sin 0 * cos 0 + cos 0 * sin 0 ∧
    cos (0 : ℂ) ^ 2 + sin (0 : ℂ) ^ 2 = 1 :=
  ⟨cos_add_via_euler 0 0, sin_add_via_euler 0 0, cos_sq_add_sin_sq_via_euler 0⟩

-- Zone 7: Smoke Test / Exports Summary
example (z w : ℂ) : cos (z - w) = cos z * cos w + sin z * sin w :=
  cos_sub_via_euler z w

example (z w : ℂ) : sin (z - w) = sin z * cos w - cos z * sin w :=
  sin_sub_via_euler z w

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TrigAdditionViaEuler
