import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.OperatorTraceProperties

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.OperatorTraceProperties
# Markdown Proof: [[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity
  Obstruction of Operator Trace]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Dropping `1 ≤ Module.finrank 𝔽 V` allows the zero-dimensional space `V = Fin 0 → ℂ`,
-- where `[0, 0] = 0 = 1 • I_V` despite `α = 1 ≠ 0`.
/--
Demonstrates that removing the positive-dimension hypothesis from `commutator_ne_smul_id`
admits a concrete zero-dimensional model over `ℂ` in which the commutator equals a nonzero
scalar multiple of the identity operator.
-/
lemma commutator_ne_smul_id_dim_zero_counterexample :
    ∃ (α : ℂ) (S T : (Fin 0 → ℂ) →ₗ[ℂ] (Fin 0 → ℂ)),
      Module.finrank ℂ (Fin 0 → ℂ) = 0 ∧
      α ≠ 0 ∧
      S.comp T - T.comp S = α • (LinearMap.id : (Fin 0 → ℂ) →ₗ[ℂ] (Fin 0 → ℂ)) := by
  refine ⟨1, 0, 0, by simp, one_ne_zero, ?_⟩
  ext v i
  exact Fin.elim0 i

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]
    (h_dim : 1 ≤ Module.finrank 𝔽 V)
    (α : 𝔽)
    (h_alpha : α ≠ 0)
    (S T : V →ₗ[𝔽] V) : True := by
  have _ := h_dim
  have _ := h_alpha
  have _ := S
  have _ := T
  fail_if_success
    (have _ : ¬ (S.comp T - T.comp S ≠ α • (LinearMap.id : V →ₗ[𝔽] V)) := by aesop)
  fail_if_success
    (have _ : ¬ (S.comp T - T.comp S ≠ α • (LinearMap.id : V →ₗ[𝔽] V)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks.commutator_ne_smul_id_dim_zero_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutator_ne_smul_id_dim_zero_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.Checks
