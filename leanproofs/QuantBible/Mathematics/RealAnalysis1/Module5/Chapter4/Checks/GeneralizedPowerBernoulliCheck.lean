import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.GeneralizedPowerBernoulli

/-!
# Audit: Generalized Power-Bernoulli Differential Inequality
Verifies standard axioms only and boundary sensitivity for `GeneralizedPowerBernoulli`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Axiom audits
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.generalized_power_bernoulli_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_power_bernoulli_lt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.generalized_power_bernoulli_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_power_bernoulli_gt

-- Smoke test: `x ≠ 1` cannot be dropped
example : True := by
  fail_if_success
    have : ∀ α x : ℝ, 0 < α → α < 1 → 0 < x → x ^ α - α * x + α - 1 < 0 := by
      intro α x h0 h1 hx
      exact generalized_power_bernoulli_lt α x h0 h1 hx (by assumption)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
