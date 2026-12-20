import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.LinearityOfPrimitives

/-!
# Checks for LinearityOfPrimitives

* `#guard_msgs in #print axioms` for the main theorems.
* Sensitivity counterexample at `α = 0, β = 0`:
  `∫ 0 dx` contains the constant function `1`, which is not in `0 · ∫ f + 0 · ∫ g`
  (whose elements are identically `0` on `I`).
* `fail_if_success` smoke test confirming `(α, β) = (0, 0)` cannot satisfy `α ≠ 0 ∨ β ≠ 0`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.LinearityOfPrimitivesCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.LinearityOfPrimitives

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.LinearityOfPrimitives.linearity_of_primitives_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linearity_of_primitives_mem

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.LinearityOfPrimitives.linearity_of_primitives_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linearity_of_primitives_eq

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.LinearityOfPrimitives.linearity_of_primitives_finset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linearity_of_primitives_finset

/-- Sensitivity counterexample at `α = 0, β = 0` on `I = [0, 1]`:
`∫ (0 · f + 0 · g) = ∫ 0 = {const}` strictly contains `MinkowskiLinComb I 0 0 f g = {0}`. -/
theorem counterexample_zero_coeffs :
    IndefiniteIntegral (Set.Icc (0 : ℝ) 1) (fun x => (0 : ℝ) * (1 : ℝ) + 0 * (2 * x)) ≠
    MinkowskiLinComb (Set.Icc (0 : ℝ) 1) 0 0 (fun _ => 1) (fun x => 2 * x) := by
  intro hEq
  have h1 : (fun _ : ℝ => (1 : ℝ)) ∈
      IndefiniteIntegral (Set.Icc (0 : ℝ) 1) (fun x => (0 : ℝ) * (1 : ℝ) + 0 * (2 * x)) := by
    intro x _
    simpa using hasDerivWithinAt_const x (Set.Icc (0 : ℝ) 1) (1 : ℝ)
  rw [hEq] at h1
  rcases h1 with ⟨_, _, _, _, hzero⟩
  have h01 := hzero 0 (Set.left_mem_Icc.mpr (by norm_num))
  norm_num at h01

/-- Smoke test: the hypothesis `α ≠ 0 ∨ β ≠ 0` cannot be discharged when `α = 0, β = 0`. -/
example : True := by
  fail_if_success
    have : (0 : ℝ) ≠ 0 ∨ (0 : ℝ) ≠ 0 := by decide
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.LinearityOfPrimitivesCheck
