import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.QuotientComplementSplitting

/-!
# Audit File: QuotientComplementSplitting
# Markdown Proof: [[Proof of Quotient-Complement Splitting and Basis Lifting]]
# Purpose: Smoke test and boundary-case verification for quotient-complement splitting.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Boundary-case verification (full subspace U = ⊤ gives W = ⊥ of dimension 0)
/--
Verifies that for the full subspace `U = ⊤` of `Fin 3 → ℝ`, the zero subspace `W = ⊥`
satisfies the lower bound `finrank ℝ ((Fin 3 → ℝ) ⧸ ⊤) ≤ finrank ℝ ⊥`.
-/
lemma quotient_complement_full_subspace_check :
    Module.finrank ℝ ((Fin 3 → ℝ) ⧸ (⊤ : Submodule ℝ (Fin 3 → ℝ))) ≤
      Module.finrank ℝ (⊥ : Submodule ℝ (Fin 3 → ℝ)) := by
  exact quotient_complement_dim_le (⊤ : Submodule ℝ (Fin 3 → ℝ)) (⊥ : Submodule ℝ (Fin 3 → ℝ))
    (by simp)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (U W : Submodule F V)
    [Module.Finite F (V ⧸ U)]
    [Module.Finite F W]
    (h_sup : U ⊔ W = ⊤) : True := by
  have _ := U
  have _ := W
  have _ := h_sup
  fail_if_success
    (have _ : ¬ (Module.finrank F (V ⧸ U) ≤ Module.finrank F W) := by aesop)
  fail_if_success
    (have _ : ¬ (Module.finrank F (V ⧸ U) ≤ Module.finrank F W) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the boundary check
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.Checks.quotient_complement_full_subspace_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_complement_full_subspace_check

end QuantBible.LinearAnalysis1.Module3.Chapter5.Checks
