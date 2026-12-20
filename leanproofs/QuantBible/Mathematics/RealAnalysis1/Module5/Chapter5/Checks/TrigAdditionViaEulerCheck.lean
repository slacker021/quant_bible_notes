/-
Audit check for TrigAdditionViaEuler
Backlink: [[Proof of Trigonometric Addition Formulas via Euler's Homomorphism]]
-/

import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TrigAdditionViaEuler

/-!
# Audit Check: Trigonometric Addition Formulas via Euler's Homomorphism

Verifies axiom usage and theorem signatures for `TrigAdditionViaEuler`.
-/

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TrigAdditionViaEuler

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TrigAdditionViaEuler.cos_add_via_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cos_add_via_euler

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TrigAdditionViaEuler.sin_add_via_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sin_add_via_euler

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TrigAdditionViaEuler.cos_sub_via_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cos_sub_via_euler

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TrigAdditionViaEuler.sin_sub_via_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sin_sub_via_euler

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.TrigAdditionViaEuler.cos_sq_add_sin_sq_via_euler' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cos_sq_add_sin_sq_via_euler

-- Smoke test: verify theorem types match expected signatures
example (z w : ℂ) :
    Complex.cos (z + w) = Complex.cos z * Complex.cos w - Complex.sin z * Complex.sin w :=
  cos_add_via_euler z w

example (z w : ℂ) :
    Complex.sin (z + w) = Complex.sin z * Complex.cos w + Complex.cos z * Complex.sin w :=
  sin_add_via_euler z w

example (z w : ℂ) :
    Complex.cos (z - w) = Complex.cos z * Complex.cos w + Complex.sin z * Complex.sin w :=
  cos_sub_via_euler z w

example (z w : ℂ) :
    Complex.sin (z - w) = Complex.sin z * Complex.cos w - Complex.cos z * Complex.sin w :=
  sin_sub_via_euler z w

example (z : ℂ) : Complex.cos z ^ 2 + Complex.sin z ^ 2 = 1 :=
  cos_sq_add_sin_sq_via_euler z
