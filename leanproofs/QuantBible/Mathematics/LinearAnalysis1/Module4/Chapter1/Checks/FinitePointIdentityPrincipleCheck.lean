import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.FinitePointIdentityPrinciple

/-!
# Audit Check: Finite-Point Polynomial Identity Principle

Hypothesis-sensitivity counterexample showing that agreeing on only `m` distinct
points (rather than `m + 1`) is insufficient: for `m = 1`, `p = X` and `q = 0`
over `ℚ` both have `natDegree ≤ 1` and agree on `s = {0}` (of cardinality `1`),
yet `p ≠ q`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

/-- Counterexample showing `s.card = m + 1` cannot be weakened to `s.card = m`:
for `m = 1`, `X` and `0` in `Polynomial ℚ` have `natDegree ≤ 1` and agree on `{0}`,
yet `X ≠ 0`. -/
theorem counterexample_m_points_insufficient :
    let p : Polynomial ℚ := X
    let q : Polynomial ℚ := 0
    let s : Finset ℚ := {0}
    p.natDegree ≤ 1 ∧ q.natDegree ≤ 1 ∧ s.card = 1 ∧
      (∀ z ∈ s, p.eval z = q.eval z) ∧ p ≠ q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · simp
  · intro z hz
    simp only [Finset.mem_singleton] at hz
    subst hz
    simp
  · exact Polynomial.X_ne_zero

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
