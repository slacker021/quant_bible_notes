import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.DimensionOfQuotient

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.DimensionOfQuotient
# Markdown Proof: [[Proof of Dimension of a Quotient Space]]
# Purpose: Kernel-checked smoke test and boundary-case verification for the dimension formula.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Boundary-case verification (full subspace U = ⊤ gives quotient dimension 0)
/--
Verifies that for the full subspace `U = ⊤` of `Fin 3 → ℝ`, the quotient space has
dimension `0 = finrank V - finrank U`.
-/
lemma dimension_of_quotient_full_subspace_check :
    Module.finrank ℝ ((Fin 3 → ℝ) ⧸ (⊤ : Submodule ℝ (Fin 3 → ℝ))) = 0 := by
  have h := (dimension_of_quotient_space (⊤ : Submodule ℝ (Fin 3 → ℝ))).2.2.2
  rw [h, finrank_top]
  exact Nat.sub_self _

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (U : Submodule F V) : True := by
  have _ := U
  fail_if_success
    (have _ : ¬ (Module.finrank F V = Module.finrank F U + Module.finrank F (V ⧸ U)) := by aesop)
  fail_if_success
    (have _ : ¬ (Module.finrank F V = Module.finrank F U + Module.finrank F (V ⧸ U)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the boundary check
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.Checks.dimension_of_quotient_full_subspace_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dimension_of_quotient_full_subspace_check

end QuantBible.LinearAnalysis1.Module3.Chapter5.Checks
