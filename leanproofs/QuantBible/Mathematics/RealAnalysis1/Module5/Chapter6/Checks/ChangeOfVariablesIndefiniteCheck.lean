/-
QuantBible Lean 4 Formalization Checks
Statement: Chapter 6, Statement 6 — ChangeOfVariablesIndefinite
-/

import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChangeOfVariablesIndefinite

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.ChangeOfVariablesIndefiniteCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChangeOfVariablesIndefinite

-- Axiom checks
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChangeOfVariablesIndefinite.first_substitution_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_substitution_rule

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.ChangeOfVariablesIndefinite.second_substitution_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_substitution_rule

-- Sensitivity counterexample: omitting the Jacobian factor `φ'(t)` makes the rule false.
-- For `φ(t) = 2 * t`, `f(u) = 1`, `F(u) = u`, `(F ∘ φ)(t) = 2 * t` has derivative `2`,
-- NOT `f(φ(t)) = 1`.
theorem sensitivity_omitting_deriv_fails :
    ¬ IsPrimitiveOn (fun t : ℝ => (2 : ℝ) * t) (fun _ : ℝ => (1 : ℝ)) Set.univ := by
  intro h
  have h1 : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 1 0 := h 0 (Set.mem_univ 0)
  have h2 : HasDerivAt (fun t : ℝ => (2 : ℝ) * t) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 : ℝ)
  have heq : (1 : ℝ) = 2 := h1.unique h2
  norm_num at heq

-- Smoke test: `fail_if_success` verifying the false conclusion is rejected.
example : True := by
  fail_if_success
    have : IsPrimitiveOn (fun t : ℝ => (2 : ℝ) * t) (fun _ : ℝ => (1 : ℝ)) Set.univ := by
      exact first_substitution_rule (fun _ _ => Set.mem_univ _)
        (fun t _ => by simpa using (hasDerivAt_id t).const_mul (2 : ℝ))
        (fun u _ => hasDerivAt_id u)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.ChangeOfVariablesIndefiniteCheck
