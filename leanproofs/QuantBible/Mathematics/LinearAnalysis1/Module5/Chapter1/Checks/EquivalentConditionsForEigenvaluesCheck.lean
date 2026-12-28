import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.EquivalentConditionsForEigenvalues

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.EquivalentConditionsForEigenvalues
# Markdown Proof: [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (dropping `FiniteDimensional`)
  and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `FiniteDimensional` hypothesis using the right-shift operator on `ℕ → ℝ`,
-- which is injective but not surjective, so conditions (b) and (c) diverge at `lam = 0`.
/--
Demonstrates that removing `FiniteDimensional` allows an operator `T` (the right shift
on `ℕ → ℝ`) for which `T - 0 • I` is injective yet not surjective, showing that
finite-dimensionality is necessary for the equivalence of (b) and (c).
-/
lemma equivalent_conditions_for_eigenvalues_sensitivity_counterexample :
    ∃ (T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (lam : ℝ),
      Function.Injective (T - lam • (LinearMap.id : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ))) ∧
      ¬ Function.Surjective (T - lam • (LinearMap.id : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ))) := by
  let T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f n =>
        match n with
        | 0 => 0
        | n + 1 => f n
      map_add' := fun f g => by
        funext n
        cases n with
        | zero => simp
        | succ k => rfl
      map_smul' := fun c f => by
        funext n
        cases n with
        | zero => simp
        | succ k => rfl }
  refine ⟨T, 0, ?_, ?_⟩
  · intro f g hfg
    funext n
    have h_val := congrFun hfg (n + 1)
    simpa [T] using h_val
  · intro h_surj
    rcases h_surj (fun _ => 1) with ⟨f, hf⟩
    have h_zero := congrFun hf 0
    simp [T] at h_zero

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (lam : 𝔽) : True := by
  have _ := (T, lam)
  fail_if_success
    (have _ :
      ¬ (((∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔
          ¬ Function.Injective (T - lam • (LinearMap.id : V →ₗ[𝔽] V))) ∧
        (¬ Function.Injective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
          ¬ Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V))) ∧
        (¬ Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
          ¬ Function.Bijective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)))) := by aesop)
  fail_if_success
    (have _ :
      ¬ (((∃ v : V, v ≠ 0 ∧ T v = lam • v) ↔
          ¬ Function.Injective (T - lam • (LinearMap.id : V →ₗ[𝔽] V))) ∧
        (¬ Function.Injective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
          ¬ Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V))) ∧
        (¬ Function.Surjective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)) ↔
          ¬ Function.Bijective (T - lam • (LinearMap.id : V →ₗ[𝔽] V)))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.equivalent_conditions_for_eigenvalues_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalent_conditions_for_eigenvalues_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
