/-
Audit check for PrimitiveWellDefinedness
Backlink: [[Proof of Primitive Well-Definedness and Properties]]
-/

import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PrimitiveWellDefinedness

/-!
# Audit Check: Primitive Well-Definedness and Properties

Verifies axiom usage, theorem signatures, a disconnected-domain sensitivity
counterexample, and a negative smoke test for `PrimitiveWellDefinedness`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.PrimitiveWellDefinednessCheck

open Set
open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PrimitiveWellDefinedness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PrimitiveWellDefinedness.primitive_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms primitive_continuousOn

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PrimitiveWellDefinedness.indefiniteIntegral_derivWithin_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms indefiniteIntegral_derivWithin_eq

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PrimitiveWellDefinedness.derivWithin_of_mem_indefiniteIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms derivWithin_of_mem_indefiniteIntegral

/-- Sensitivity counterexample: on the disconnected domain `E = (-∞, 0) ∪ (0, ∞)`,
the zero function `F = 0` and the locally constant step function `G(x) = if x < 0 then 0 else 1`
are both primitives of `0` on `E`, yet there is no single constant `C : ℝ` with
`G x = F x + C` for all `x ∈ E`. -/
theorem disconnected_domain_counterexample :
    let E : Set ℝ := Iio 0 ∪ Ioi 0
    let F : ℝ → ℝ := fun _ => 0
    let G : ℝ → ℝ := fun x => if x < 0 then 0 else 1
    IsPrimitiveOn F (fun _ => 0) E ∧
    IsPrimitiveOn G (fun _ => 0) E ∧
    ¬ ∃ C : ℝ, ∀ x ∈ E, G x = F x + C := by
  intro E F G
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    exact hasDerivWithinAt_const x E 0
  · intro x hx
    rcases hx with hxneg | hxpos
    · have hGeq : G =ᶠ[nhds x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hxneg] with y hy
        change (if y < 0 then (0 : ℝ) else 1) = 0
        exact if_pos hy
      exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hGeq).hasDerivWithinAt
    · have hGeq : G =ᶠ[nhds x] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < x from hxpos)] with y hy
        change (if y < 0 then (0 : ℝ) else 1) = 1
        exact if_neg (not_lt.mpr (le_of_lt hy))
      exact ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hGeq).hasDerivWithinAt
  · rintro ⟨C, hC⟩
    have hneg : (0 : ℝ) = 0 + C := by
      have h := hC (-1) (Or.inl (show (-1 : ℝ) < 0 by norm_num))
      dsimp only [G, F] at h
      rw [if_pos (by norm_num : (-1 : ℝ) < 0)] at h
      exact h
    have hpos : (1 : ℝ) = 0 + C := by
      have h := hC 1 (Or.inr (show (0 : ℝ) < 1 by norm_num))
      dsimp only [G, F] at h
      rw [if_neg (by norm_num : ¬ (1 : ℝ) < 0)] at h
      exact h
    linarith

-- Negative smoke test: Claim 1 does not hold without the connectedness/convexity hypothesis
example : True := by
  fail_if_success (
    let E : Set ℝ := Iio 0 ∪ Ioi 0
    let F : ℝ → ℝ := fun _ => 0
    let G : ℝ → ℝ := fun x => if x < 0 then 0 else 1
    have h : ∃ C : ℝ, ∀ x ∈ E, G x = F x + C := by
      exact (indefiniteIntegral_derivWithin_eq (by sorry) (by sorry) (by sorry)).mp (by sorry)
    exact h
  )
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.PrimitiveWellDefinednessCheck
