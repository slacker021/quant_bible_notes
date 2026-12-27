import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.DerivativeDistinctZeros

/-!
# Check: Derivative Criterion for Distinct Complex Zeros

Verifies the counterexample `p(z) = (z - 1)^2` which shares the common zero `z = 1`
with its derivative and fails `p.roots.Nodup`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

/-- Counterexample check: `p(z) = (z - 1)^2` has degree `2 ≥ 1`, shares the
common zero `z = 1` with its derivative `p'(z) = 2(z - 1)`, and therefore
does not have distinct roots (`¬p.roots.Nodup`). -/
theorem repeated_root_common_zero_check :
    let p : Polynomial ℂ := (X - 1) ^ 2
    1 ≤ p.natDegree ∧
      (p.eval 1 = 0 ∧ p.derivative.eval 1 = 0) ∧
      ¬p.roots.Nodup := by
  dsimp only
  have hdeg_eq : ((X - 1) ^ 2 : Polynomial ℂ).natDegree = 2 := by
    compute_degree!
  have hdeg : 1 ≤ ((X - 1) ^ 2 : Polynomial ℂ).natDegree := by
    omega
  have hcommon :
      ((X - 1) ^ 2 : Polynomial ℂ).eval 1 = 0 ∧
        ((X - 1) ^ 2 : Polynomial ℂ).derivative.eval 1 = 0 := by
    simp [derivative_pow]
  have hnot_nodup : ¬((X - 1) ^ 2 : Polynomial ℂ).roots.Nodup := by
    intro hnodup
    exact ((roots_nodup_iff_no_common_zero_derivative hdeg).mp hnodup) 1 hcommon
  exact ⟨hdeg, hcommon, hnot_nodup⟩

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
