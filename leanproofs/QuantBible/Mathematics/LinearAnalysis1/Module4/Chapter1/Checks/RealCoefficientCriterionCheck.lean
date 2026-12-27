import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.RealCoefficientCriterion

/-!
# Audit Check: Real-Coefficient Criterion via Real-Valued Sampling

Verifies sharpness of the `m + 1` real-valued sampling hypothesis:
`p(z) = I * z` has `natDegree ≤ 1`, takes the real value `0` at `x = 0`,
yet fails the real-coefficient conclusion since `(p.coeff 1).im = 1 ≠ 0`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

/-- Counterexample showing `m` (instead of `m + 1`) real sample points do not suffice:
`p(z) = I * z` satisfies `p.natDegree ≤ 1` and `(p.eval 0).im = 0`, yet `(p.coeff 1).im ≠ 0`. -/
example :
    let p : Polynomial ℂ := C Complex.I * X
    p.natDegree ≤ 1 ∧ (p.eval (0 : ℂ)).im = 0 ∧ (p.coeff 1).im ≠ 0 := by
  intro p
  refine ⟨?_, ?_, ?_⟩
  · dsimp [p]
    compute_degree!
  · simp [p]
  · simp [p]

#check @QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.real_coefficient_criterion

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
