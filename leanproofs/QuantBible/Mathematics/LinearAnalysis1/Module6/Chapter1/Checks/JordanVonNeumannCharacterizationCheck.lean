import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.JordanVonNeumannCharacterization

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.JordanVonNeumannCharacterization
# Markdown Proof: [[Proof of the Jordan-von Neumann Characterization of Inner Product Norms]]
# Purpose: Automated-solver smoke test for the Jordan-von Neumann characterization.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1.Checks

-- Audit 1: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
    (x y : U) : True := by
  have _ := (x, y)
  fail_if_success
    (have _ : ¬ (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by aesop)
  trivial

example (p : ℝ) (hp : 0 < p) : True := by
  have _ := hp
  fail_if_success
    (have _ : ¬ ((∀ u v : ℝ × ℝ,
      lpNormR2 p (u + v) ^ 2 + lpNormR2 p (u - v) ^ 2 =
        2 * (lpNormR2 p u ^ 2 + lpNormR2 p v ^ 2)) ↔ p = 2) := by aesop)
  trivial

end QuantBible.LinearAnalysis1.Module6.Chapter1.Checks
