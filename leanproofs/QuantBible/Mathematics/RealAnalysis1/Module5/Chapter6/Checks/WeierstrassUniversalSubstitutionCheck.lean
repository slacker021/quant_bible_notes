/-
QuantBible Lean 4 Formalization Checks
Statement: Chapter 6, Statement 11 — WeierstrassUniversalSubstitution
-/

import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.WeierstrassUniversalSubstitution

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.WeierstrassUniversalSubstitutionCheck

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.WeierstrassUniversalSubstitution

-- Axiom checks
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.WeierstrassUniversalSubstitution.sin_half_angle_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sin_half_angle_identity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.WeierstrassUniversalSubstitution.cos_half_angle_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cos_half_angle_identity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.WeierstrassUniversalSubstitution.hasDerivAt_weierstrass_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_weierstrass_inv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.WeierstrassUniversalSubstitution.weierstrass_universal_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weierstrass_universal_substitution

-- Sensitivity counterexample: at the excluded boundary point `x = π`, `cos (x / 2) = 0`,
-- so `x = π` is outside `I_0 = (-π, π)` and the substitution hypothesis `cos (x / 2) ≠ 0` fails.
theorem sensitivity_cos_half_zero_at_pi :
    Real.cos (Real.pi / 2) = 0 ∧ Real.pi ∉ weierstrassInterval 0 := by
  constructor
  · exact Real.cos_pi_div_two
  · intro h
    rcases h with ⟨_, hhi⟩
    simp at hhi

-- Smoke test: `fail_if_success` verifying that `Real.cos (Real.pi / 2) ≠ 0` is rejected.
example : True := by
  fail_if_success
    (have : Real.cos (Real.pi / 2) ≠ 0 := by norm_num)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.WeierstrassUniversalSubstitutionCheck
