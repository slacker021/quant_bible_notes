import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.ParallelogramAndApollonius

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.ParallelogramAndApollonius
# Markdown Proof: [[Proof of the Parallelogram Equality and Apollonius Identity]]
# Purpose: Automated-solver smoke test for the parallelogram equality, midpoint identity, and Apollonius's identity.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v : V) : True := by
  have _ := (u, v)
  fail_if_success
    (have _ : ¬ (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by aesop)
  fail_if_success
    (have _ : ¬ (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) := by linarith)
  trivial

example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (u v w : V) : True := by
  have _ := (u, v, w)
  fail_if_success
    (have _ :
      ¬ (‖w - ((1 / 2 : ℝ) : 𝕜) • (u + v)‖ ^ 2 =
        (‖w - u‖ ^ 2 + ‖w - v‖ ^ 2) / 2 - ‖u - v‖ ^ 2 / 4) := by aesop)
  trivial

end QuantBible.LinearAnalysis1.Module6.Chapter1.Checks
