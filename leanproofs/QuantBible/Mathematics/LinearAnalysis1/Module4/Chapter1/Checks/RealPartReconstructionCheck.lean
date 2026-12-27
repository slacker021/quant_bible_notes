import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.RealPartReconstruction

/-!
# Audit Check: Real-Part Reconstruction of Complex Linear Functionals

Hypothesis-sensitivity counterexample showing that `ℂ`-linearity of `φ` is
essential: for complex conjugation `starRingEnd ℂ : ℂ → ℂ`, which is `ℝ`-linear
(and conjugate-linear over `ℂ`) but NOT `ℂ`-linear, its real part
`σ z := (conj z).re = z.re` fails the reconstruction formula at `z = i`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

/-- Complex conjugation viewed as an `ℝ`-linear map `ℂ →ₗ[ℝ] ℂ`. -/
noncomputable def conjRealLinear : ℂ →ₗ[ℝ] ℂ :=
  Complex.conjAe.toLinearMap

/-- Counterexample showing `ℂ`-linearity cannot be weakened to `ℝ`-linearity
(or conjugate-linearity): for `ψ = conj`, `ψ i = -i`, whereas the reconstruction
formula gives `Re(conj i) - i · Re(conj (i · i)) = 0 - i · (-1) = i ≠ -i`. -/
theorem conj_fails_reconstruction :
    conjRealLinear Complex.I ≠
      ((conjRealLinear Complex.I).re : ℂ) -
        Complex.I * ((conjRealLinear (Complex.I • Complex.I)).re : ℂ) := by
  intro h
  have him := congrArg Complex.im h
  simp [conjRealLinear] at him
  norm_num at him

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
