import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NonexistenceMultiplicativeFunctionals

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NonexistenceMultiplicativeFunctionals
# Markdown Proof: [[Proof of Nonexistence of Nontrivial Multiplicative Linear Functionals on Operator Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the dimension premise `1 < Module.finrank 𝔽 V` and takes `V = ℝ`,
-- where `φ(T) = T(1)` is a nonzero multiplicative linear functional.
/--
Demonstrates that removing the hypothesis `1 < Module.finrank 𝔽 V` admits a
concrete space `V = ℝ` (`finrank = 1`) carrying the nonzero multiplicative
linear functional `φ(T) = T(1)`.
-/
lemma nonexistence_multiplicative_functionals_sensitivity_counterexample :
    ∃ (φ : (ℝ →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ),
      (∀ S T : ℝ →ₗ[ℝ] ℝ, φ (S.comp T) = φ S * φ T) ∧ φ ≠ 0 := by
  let φ : (ℝ →ₗ[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun T => T 1
      map_add' := fun S T => rfl
      map_smul' := fun c T => rfl }
  refine ⟨φ, ?_, ?_⟩
  · intro S T
    change S (T 1) = S 1 * T 1
    have h_eq : T 1 = T 1 • (1 : ℝ) := by simp
    conv_lhs => rw [h_eq]
    rw [S.map_smul]
    simp [smul_eq_mul, mul_comm]
  · intro h_zero
    have h_id : φ LinearMap.id = 0 := by rw [h_zero]; rfl
    norm_num [φ] at h_id

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 V : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [FiniteDimensional 𝔽 V]
    (h_dim : 1 < Module.finrank 𝔽 V)
    (φ : (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽)
    (h_mul : ∀ S T : V →ₗ[𝔽] V, φ (S.comp T) = φ S * φ T) : True := by
  have _ := h_dim
  have _ := h_mul
  fail_if_success
    (have _ : φ ≠ 0 := by aesop)
  fail_if_success
    (have _ : φ ≠ 0 := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.nonexistence_multiplicative_functionals_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonexistence_multiplicative_functionals_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
