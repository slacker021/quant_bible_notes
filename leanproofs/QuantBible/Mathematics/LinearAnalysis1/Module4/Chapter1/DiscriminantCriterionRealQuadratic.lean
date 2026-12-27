import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Discriminant Criterion for Real Quadratic Factorization

Formalization of:
`src/Mathematics/Linear Analysis 1/Module 4 - Polynomials/Proofs and Derivations/
Proof of Discriminant Criterion for Real Quadratic Factorization.md`

For arbitrary real scalars `b c : ℝ`, there exist `r1 r2 : ℝ` such that
`∀ x : ℝ, x ^ 2 + b * x + c = (x - r1) * (x - r2)` if and only if `b ^ 2 ≥ 4 * c`.
-/

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1

/-- Completing the square identity: for all `b c x : ℝ`,
`x ^ 2 + b * x + c = (x + b / 2) ^ 2 + (c - b ^ 2 / 4)`. -/
private theorem completing_the_square (b c x : ℝ) :
    x ^ 2 + b * x + c = (x + b / 2) ^ 2 + (c - b ^ 2 / 4) := by
  ring

/-- Discriminant criterion for real quadratic factorization:
a monic real quadratic `x ^ 2 + b * x + c` factors as `(x - r1) * (x - r2)` over `ℝ`
if and only if `b ^ 2 ≥ 4 * c`. -/
theorem discriminant_criterion_real_quadratic (b c : ℝ) :
    (∃ r1 r2 : ℝ, ∀ x : ℝ, x ^ 2 + b * x + c = (x - r1) * (x - r2)) ↔ b ^ 2 ≥ 4 * c := by
  constructor
  · rintro ⟨r1, r2, hfac⟩
    by_contra hlt
    push Not at hlt
    have hpos : c - b ^ 2 / 4 > 0 := by linarith
    have hsq : (r1 + b / 2) ^ 2 ≥ 0 := sq_nonneg (r1 + b / 2)
    have heval := hfac r1
    rw [completing_the_square] at heval
    linarith
  · intro hge
    have hnonneg : b ^ 2 / 4 - c ≥ 0 := by linarith
    let d : ℝ := Real.sqrt (b ^ 2 / 4 - c)
    have hd_sq : d ^ 2 = b ^ 2 / 4 - c := Real.sq_sqrt hnonneg
    refine ⟨-b / 2 - d, -b / 2 + d, fun x => ?_⟩
    rw [completing_the_square]
    nlinarith

/-- Non-vacuity witness: `b = -5`, `c = 6` satisfies `b ^ 2 ≥ 4 * c` and factors as
`x ^ 2 - 5 * x + 6 = (x - 2) * (x - 3)`. -/
example : (-5 : ℝ) ^ 2 ≥ 4 * 6 ∧
    ∃ r1 r2 : ℝ, ∀ x : ℝ, x ^ 2 + (-5) * x + 6 = (x - r1) * (x - r2) := by
  refine ⟨by norm_num, 2, 3, fun x => by ring⟩

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.discriminant_criterion_real_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms discriminant_criterion_real_quadratic

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1
