import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter3.LinearityOfMatrixRepresentation

/-!
# Audit File for: LinearityOfMatrixRepresentation
# Markdown Proof: [[Proof of Linearity of Matrix Representation]]
# Purpose: Lightweight poison-pill smoke test for `matrix_rep_add` and `matrix_rep_smul`.
  Because both propositions are quantified solely over canonical algebraic typeclasses and
  bases without additional `Prop` hypotheses, Audit 1 is exempt per the Lean 4 Counterexample
  guidelines.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter3.Checks

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W]
    {n m : ℕ}
    (bV : Module.Basis (Fin n) 𝔽 V)
    (bW : Module.Basis (Fin m) 𝔽 W)
    (c : 𝔽)
    (S T : V →ₗ[𝔽] W) : True := by
  have _ := (bV, bW, c, S, T)
  fail_if_success
    (have _ : LinearMap.toMatrix bV bW (S + T) ≠
        LinearMap.toMatrix bV bW S + LinearMap.toMatrix bV bW T := by aesop)
  fail_if_success
    (have _ : LinearMap.toMatrix bV bW (c • T) ≠
        c • LinearMap.toMatrix bV bW T := by aesop)
  trivial

end QuantBible.LinearAnalysis1.Module3.Chapter3.Checks
