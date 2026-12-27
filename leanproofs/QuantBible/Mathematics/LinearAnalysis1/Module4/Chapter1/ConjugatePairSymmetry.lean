import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Basic

/-!
# Conjugate-Pair Symmetry of Nonreal Zeros

If $p \in \mathbb{R}[X]$ is a polynomial with real coefficients and $z \in \mathbb{C}$ satisfies
$p(z) = 0$, then its complex conjugate $\overline{z}$ also satisfies $p(\overline{z}) = 0$.

Source:
`src/Mathematics/Linear Analysis 1/Module 4 - Polynomials/Proofs and Derivations/`
`Proof of Conjugate-Pair Symmetry of Nonreal Zeros.md`
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

/-- **Conjugate-Pair Symmetry of Zeros**: for any polynomial `p : Polynomial ℝ` evaluated in `ℂ`,
if `z` is a root of `p` then `starRingEnd ℂ z` is also a root of `p`. -/
theorem conjugate_pair_symmetry (p : Polynomial ℝ) (z : ℂ)
    (hz : p.eval₂ (algebraMap ℝ ℂ) z = 0) :
    p.eval₂ (algebraMap ℝ ℂ) (starRingEnd ℂ z) = 0 := by
  have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
    ext r
    simp
  have h := congr_arg (starRingEnd ℂ) hz
  rw [Polynomial.hom_eval₂, hcomp, map_zero] at h
  exact h

/-- Non-vacuity witness: `p(X) = X^2 + 1` over `ℝ` has root `z = i`, and therefore also root
`starRingEnd ℂ i = -i`. -/
example :
    (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval₂ (algebraMap ℝ ℂ) Complex.I = 0 ∧
      (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval₂ (algebraMap ℝ ℂ)
        (starRingEnd ℂ Complex.I) = 0 := by
  have hi : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval₂ (algebraMap ℝ ℂ) Complex.I = 0 := by
    simp [Complex.I_sq]
  exact ⟨hi, conjugate_pair_symmetry _ _ hi⟩

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.conjugate_pair_symmetry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjugate_pair_symmetry

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
