import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.SpectralInvarianceOfOperatorProductsAndDualOperators

/-!
# Audit File for: SpectralInvarianceOfOperatorProductsAndDualOperators
# Markdown Proof: [[Proof of Spectral Invariance of Operator Products and Dual Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (dropping `FiniteDimensional`)
  and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `FiniteDimensional` hypothesis using the left shift `S` and right shift `T`
-- on `ℕ → ℝ`: `S ∘ T = id` has no eigenvalue `0`, while `(T ∘ S) e₀ = 0` so `0` is an
-- eigenvalue of `T ∘ S`.
/--
Demonstrates that removing `FiniteDimensional` allows operators `S, T` on `ℕ → ℝ`
(left shift and right shift) such that `0` is an eigenvalue of `T ∘ S` but not of `S ∘ T`,
showing that finite-dimensionality is necessary for `σ(ST) = σ(TS)`.
-/
lemma spectral_invariance_of_operator_products_sensitivity_counterexample :
    ∃ (S T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)),
      (∃ w : ℕ → ℝ, w ≠ 0 ∧ (T.comp S) w = (0 : ℝ) • w) ∧
      ¬ (∃ v : ℕ → ℝ, v ≠ 0 ∧ (S.comp T) v = (0 : ℝ) • v) := by
  let S : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
    { toFun := fun f n => f (n + 1)
      map_add' := fun f g => by funext n; rfl
      map_smul' := fun c f => by funext n; rfl }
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
  refine ⟨S, T, ?_, ?_⟩
  · let e0 : ℕ → ℝ := fun n => if n = 0 then 1 else 0
    refine ⟨e0, ?_, ?_⟩
    · intro h
      have h0 : e0 0 = 0 := congrFun h 0
      simp [e0] at h0
    · funext n
      cases n with
      | zero => simp [S, T, e0]
      | succ k => simp [S, T, e0]
  · rintro ⟨v, hv_ne, hv_eig⟩
    apply hv_ne
    funext n
    have h_val := congrFun hv_eig n
    simpa [S, T] using h_val

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (S T : V →ₗ[𝔽] V) : True := by
  have _ := (S, T)
  fail_if_success
    (have _ :
      ¬ ((∀ lam : 𝔽,
            (∃ v : V, v ≠ 0 ∧ (S.comp T) v = lam • v) ↔
              (∃ w : V, w ≠ 0 ∧ (T.comp S) w = lam • w)) ∧
          (∀ lam : 𝔽,
            (∃ φ : Module.Dual 𝔽 V, φ ≠ 0 ∧ T.dualMap φ = lam • φ) ↔
              (∃ v : V, v ≠ 0 ∧ T v = lam • v))) := by aesop)
  fail_if_success
    (have _ :
      ¬ ((∀ lam : 𝔽,
            (∃ v : V, v ≠ 0 ∧ (S.comp T) v = lam • v) ↔
              (∃ w : V, w ≠ 0 ∧ (T.comp S) w = lam • w)) ∧
          (∀ lam : 𝔽,
            (∃ φ : Module.Dual 𝔽 V, φ ≠ 0 ∧ T.dualMap φ = lam • φ) ↔
              (∃ v : V, v ≠ 0 ∧ T v = lam • v))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.spectral_invariance_of_operator_products_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_invariance_of_operator_products_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
