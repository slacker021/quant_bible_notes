import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.ConjugatePairSymmetry

/-!
# Audit Check: Conjugate-Pair Symmetry

Demonstrates that the real-coefficient hypothesis is sharp: the complex-coefficient polynomial
`p(z) = z - i` has `i` as a root, yet `starRingEnd ℂ i = -i` is not a root of `p`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

theorem complex_coeff_counterexample :
    ∃ (p : Polynomial ℂ) (z : ℂ), p.eval z = 0 ∧ p.eval (starRingEnd ℂ z) ≠ 0 := by
  refine ⟨Polynomial.X - Polynomial.C Complex.I, Complex.I, ?_, ?_⟩
  · simp
  · simp only [Complex.conj_I, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, ne_eq]
    intro h
    have him := congr_arg Complex.im h
    norm_num at him

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
