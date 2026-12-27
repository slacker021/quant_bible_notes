import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.LagrangeInterpolation

/-!
# Audit File: LagrangeInterpolation
# Markdown Proof: [[Proof of Lagrange Polynomial Interpolation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample verifying that non-injective
  nodes fail for distinct target values.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing injectivity of the nodes `z` causes Lagrange interpolation
to fail when distinct target values are assigned to repeated nodes.
-/
lemma non_injective_nodes_counterexample :
    ∃ (z w : Fin 2 → ℚ),
      ¬ Function.Injective z ∧
      ¬ ∃ p : ℚ[X], ∀ k : Fin 2, p.eval (z k) = w k := by
  refine ⟨![0, 0], ![2, 5], ?_, ?_⟩
  · intro hz
    have h01 : (0 : Fin 2) = 1 := hz (by simp)
    simp at h01
  · rintro ⟨p, hp⟩
    have h0 : p.eval 0 = 2 := by simpa using hp 0
    have h1 : p.eval 0 = 5 := by simpa using hp 1
    linarith

-- Audit 2: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.non_injective_nodes_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_injective_nodes_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
