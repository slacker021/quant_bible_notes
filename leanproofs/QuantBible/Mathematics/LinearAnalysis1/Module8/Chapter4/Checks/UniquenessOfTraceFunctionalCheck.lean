module

public import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.UniquenessOfTraceFunctional

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module8.Chapter4.UniquenessOfTraceFunctional
# Markdown Proof: [[Proof of Uniqueness of the Trace Functional up to Scalar Scaling]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter4.Checks

public section

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the cyclic-invariance premise and exhibits the `(0, 1)` matrix-entry functional
-- on `ℂ²`, which is linear and non-zero yet fails to be a scalar multiple of the trace.
/--
Demonstrates that cyclic invariance is strictly necessary: the `(0, 1)` entry functional
on `End_ℂ(ℂ²)` is linear, yet cannot be written as `c * tr` for any `c : ℂ`.
-/
lemma uniqueness_of_trace_functional_sensitivity_counterexample :
    ∃ (φ : ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ℂ),
      ¬ (∀ S T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ), φ (S.comp T) = φ (T.comp S)) ∧
      ¬ (∃ c : ℂ, ∀ T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ),
        φ T = c * LinearMap.trace ℂ (Fin 2 → ℂ) T) := by
  let b := Pi.basisFun ℂ (Fin 2)
  let φ : ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ℂ :=
    { toFun := fun T => LinearMap.toMatrix b b T 0 1
      map_add' := fun S T => by simp [map_add]
      map_smul' := fun c T => by simp [map_smul] }
  have h_not_trace : ¬ (∃ c : ℂ, ∀ T, φ T = c * LinearMap.trace ℂ (Fin 2 → ℂ) T) := by
    rintro ⟨c, hc⟩
    have h_id := hc LinearMap.id
    have hc_zero : c = 0 := by
      simpa [φ, LinearMap.toMatrix_id, LinearMap.trace_id] using h_id.symm
    let M01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r s => if r = 0 ∧ s = 1 then 1 else 0
    let E01 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := (LinearMap.toMatrix b b).symm M01
    have h_E01 := hc E01
    rw [hc_zero, zero_mul] at h_E01
    simp [φ, E01, M01] at h_E01
  have h_not_cyc : ¬ (∀ S T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ), φ (S.comp T) = φ (T.comp S)) := by
    intro h_cyc
    have h_equiv :=
      QuantBible.LinearAnalysis1.Module8.Chapter4.uniqueness_of_trace_functional_equiv φ
    exact h_not_trace (h_equiv.2.mp (h_equiv.1.mp h_cyc))
  exact ⟨φ, h_not_cyc, h_not_trace⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (h_pos : 0 < Module.finrank 𝔽 V)
    (φ : (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽)
    (h_cyc : ∀ S T : V →ₗ[𝔽] V, φ (S.comp T) = φ (T.comp S))
    (h_id : φ LinearMap.id = (Module.finrank 𝔽 V : 𝔽)) : True := by
  have _ := h_pos
  have _ := φ
  have _ := h_cyc
  have _ := h_id
  fail_if_success
    (have _ : φ ≠ LinearMap.trace 𝔽 V := by aesop)
  fail_if_success
    (have _ : φ ≠ LinearMap.trace 𝔽 V := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.Checks.uniqueness_of_trace_functional_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_trace_functional_sensitivity_counterexample

end

end QuantBible.LinearAnalysis1.Module8.Chapter4.Checks
