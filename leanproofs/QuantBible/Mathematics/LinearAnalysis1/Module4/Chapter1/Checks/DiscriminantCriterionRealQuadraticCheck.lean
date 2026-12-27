import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.DiscriminantCriterionRealQuadratic

/-!
# Audit Check: Discriminant Criterion for Real Quadratic Factorization

Negative / irreducibility check: `b = 0, c = 1` gives `x ^ 2 + 1`, which has `b ^ 2 < 4 * c`
and therefore admits no real linear factorization.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

example : ¬ ∃ r1 r2 : ℝ, ∀ x : ℝ, x ^ 2 + 0 * x + 1 = (x - r1) * (x - r2) := by
  rw [QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.discriminant_criterion_real_quadratic]
  norm_num

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
