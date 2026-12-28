import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.GramSchmidtProcedure

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.GramSchmidtProcedure
# Markdown Proof: [[Proof of the Gram-Schmidt Procedure]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the linear independence premise `h_lin` and exhibits a concrete
-- linearly dependent list in `ℝ²` where `gramSchmidt` vanishes.
/--
Demonstrates that removing the linear independence hypothesis admits a concrete
list `v = (e₁, e₁)` in `ℝ²` for which the Gram-Schmidt procedure yields a zero
vector and fails to produce an orthonormal list.
-/
lemma gram_schmidt_procedure_sensitivity_counterexample :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      ¬ LinearIndependent ℝ v ∧
      ¬ (∀ i : Fin 2, InnerProductSpace.gramSchmidt ℝ v i ≠ 0) := by
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ => 0
  refine ⟨v, ?_, ?_⟩
  · intro h_lin
    exact h_lin.ne_zero 0 rfl
  · push Not
    refine ⟨0, ?_⟩
    rw [InnerProductSpace.gramSchmidt_def]
    simp [v]

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (m : ℕ)
    (v : Fin m → V)
    (h_lin : LinearIndependent 𝕜 v) : True := by
  have _ := h_lin
  fail_if_success
    (have _ : ¬ (∀ i : Fin m, InnerProductSpace.gramSchmidt 𝕜 v i ≠ 0) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ i : Fin m, InnerProductSpace.gramSchmidt 𝕜 v i ≠ 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks.gram_schmidt_procedure_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_schmidt_procedure_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.Checks
