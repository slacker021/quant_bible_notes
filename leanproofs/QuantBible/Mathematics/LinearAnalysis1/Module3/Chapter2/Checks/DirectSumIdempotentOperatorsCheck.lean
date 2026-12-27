import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.DirectSumIdempotentOperators

/-!
# Audit File for: DirectSumIdempotentOperators (Module 3, Chapter 2)
# Markdown Proof: [[Proof of Direct-Sum Decomposition Induced by Idempotent Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the idempotence hypothesis `P.comp P = P` and exhibits the nilpotent operator
-- `P(x₁, x₂) = (x₂, 0)` on `ℝ²`, for which `e₁ = (1, 0) ∈ ker P ∩ range P` is nonzero.
/--
Demonstrates that removing the idempotence premise `P.comp P = P` admits a concrete linear
operator `P(x₁, x₂) = (x₂, 0)` on `ℝ²` whose null space and range intersect non-trivially.
-/
lemma direct_sum_idempotent_operators_sensitivity_counterexample :
    ∃ P : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      ¬ (LinearMap.ker P ⊔ LinearMap.range P = ⊤ ∧
          LinearMap.ker P ⊓ LinearMap.range P = ⊥) := by
  let P : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 1 else 0
      map_add' := by
        intro x y
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      map_smul' := by
        intro c x
        ext i
        by_cases hi : i = 0 <;> simp [hi] }
  refine ⟨P, ?_⟩
  rintro ⟨_, h_inf⟩
  let e1 : Fin 2 → ℝ := fun i => if i = 0 then 1 else 0
  have h_e1_ker : e1 ∈ LinearMap.ker P := by
    rw [LinearMap.mem_ker]
    ext i
    by_cases hi : i = 0 <;> simp [P, e1, hi]
  have h_e1_range : e1 ∈ LinearMap.range P := by
    refine ⟨fun _ => 1, ?_⟩
    ext i
    by_cases hi : i = 0 <;> simp [P, e1, hi]
  have h_e1_inf : e1 ∈ LinearMap.ker P ⊓ LinearMap.range P := ⟨h_e1_ker, h_e1_range⟩
  rw [h_inf] at h_e1_inf
  have h_zero : e1 = 0 := h_e1_inf
  have h_at_0 := congr_fun h_zero 0
  simp [e1] at h_at_0

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 V : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    (P : V →ₗ[𝔽] V)
    (h_idem : P.comp P = P) : True := by
  have _ := P
  have _ := h_idem
  fail_if_success
    (have _ : ¬ (LinearMap.ker P ⊔ LinearMap.range P = ⊤ ∧
        LinearMap.ker P ⊓ LinearMap.range P = ⊥) := by aesop)
  fail_if_success
    (have _ : ¬ (LinearMap.ker P ⊔ LinearMap.range P = ⊤ ∧
        LinearMap.ker P ⊓ LinearMap.range P = ⊥) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.direct_sum_idempotent_operators_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_idempotent_operators_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
