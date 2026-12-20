/-
Checks for `QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.InvarianceUnderDiffeomorphisms`.
- Axiom checks via `#guard_msgs in #print axioms`
- Sensitivity counterexample showing that omitting the `φ'` factor breaks `(F ∘ φ)' = f ∘ φ`
- `fail_if_success` smoke test verifying the missing-factor statement cannot be proved by `rfl`
-/

import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.InvarianceUnderDiffeomorphisms

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.InvarianceUnderDiffeomorphismsCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.InvarianceUnderDiffeomorphisms

/-! ## Axiom Checks -/

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.InvarianceUnderDiffeomorphisms.primitive_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms primitive_pullback

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.InvarianceUnderDiffeomorphisms.primitive_pushforward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms primitive_pushforward

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.InvarianceUnderDiffeomorphisms.constant_shift_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constant_shift_preserved

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.InvarianceUnderDiffeomorphisms.nonvacuity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonvacuity_witness

/-! ## Sensitivity Counterexample -/

/-- Omitting the Jacobian factor `φ'(t)` breaks the pullback identity:
for `F(x) = x`, `f(x) = 1`, `φ(t) = 2t`, we have `(F ∘ φ)'(t) = 2 ≠ 1 = f(φ(t))`. -/
theorem missing_jacobian_factor_counterexample :
    ∃ (F f φ : ℝ → ℝ) (t : ℝ),
      IsPrimitiveOn F f Set.univ ∧
      deriv (F ∘ φ) t ≠ f (φ t) := by
  refine ⟨id, (fun _ => 1), (fun t => 2 * t), 0, ?_, ?_⟩
  · intro x _
    exact hasDerivAt_id x
  · have h : HasDerivAt (fun s : ℝ => 2 * s) 2 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
    simp [h.deriv]

/-! ## Negative Smoke Test -/

example : (2 : ℝ) ≠ 1 := by
  fail_if_success rfl
  norm_num

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.InvarianceUnderDiffeomorphismsCheck
