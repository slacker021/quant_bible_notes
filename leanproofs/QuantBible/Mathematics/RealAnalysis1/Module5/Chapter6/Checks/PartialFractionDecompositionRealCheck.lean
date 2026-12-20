import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PartialFractionDecompositionReal

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PartialFractionDecompositionReal
# Markdown Proof: [[Proof of Partial Fraction Decomposition Theorem over the Real Field]]
# Purpose: Kernel-checked sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.PartialFractionDecompositionRealCheck

open Polynomial
open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.PartialFractionDecompositionReal

-- Audit 1: Kernel-Checked Sensitivity Counterexample (Non-Coprime Denominators)
/-- When `Q₁ = X` and `Q₂ = X` are not coprime, `P = 1` admits no polynomial splitting
`1 = P₁ * X + P₂ * X` (even though `deg(1) < deg(X * X)`). -/
theorem non_coprime_split_counterexample :
    ¬ ∃ P₁ P₂ : Polynomial ℝ,
      IsCoprimeSplitting (1 : Polynomial ℝ) X X P₁ P₂ := by
  rintro ⟨P₁, P₂, hsplit, _, _⟩
  have heval := congrArg (Polynomial.eval (0 : ℝ)) hsplit
  simp [eval_add, eval_mul] at heval

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (P Q₁ Q₂ : Polynomial ℝ)
    (hcop : IsCoprime Q₁ Q₂)
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0)
    (hdeg : IsProperFraction P (Q₁ * Q₂)) : True := by
  have _ := hcop
  have _ := hQ₁
  have _ := hQ₂
  have _ := hdeg
  fail_if_success
    (have _ : ¬ ∃ P₁ P₂ : Polynomial ℝ, IsCoprimeSplitting P Q₁ Q₂ P₁ P₂ := by aesop)
  fail_if_success
    (have _ : ¬ ∃ P₁ P₂ : Polynomial ℝ, IsCoprimeSplitting P Q₁ Q₂ P₁ P₂ := by ring)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.PartialFractionDecompositionRealCheck.non_coprime_split_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_coprime_split_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter6.Checks.PartialFractionDecompositionRealCheck
