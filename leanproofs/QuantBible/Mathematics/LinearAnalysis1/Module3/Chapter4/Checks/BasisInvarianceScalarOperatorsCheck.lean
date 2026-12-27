import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.BasisInvarianceScalarOperators

/-!
# Audit File for: BasisInvarianceScalarOperators
# Markdown Proof: [[Proof of Basis-Invariance Characterization of Scalar Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Exhibits a concrete non-scalar linear operator on `Fin 2 → ℝ` (projection onto the
first coordinate), demonstrating that dropping the basis-invariance premise allows
non-scalar operators whose conclusion fails.
-/
lemma basis_invariance_scalar_operators_sensitivity_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      ¬ (∃ c : ℝ, T = c • LinearMap.id) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v i => if i = 0 then v 0 else 0
      map_add' := fun u v => by
        funext i
        by_cases hi : i = 0 <;> simp [hi]
      map_smul' := fun c v => by
        funext i
        by_cases hi : i = 0 <;> simp [hi] }
  refine ⟨T, ?_⟩
  rintro ⟨c, hc⟩
  have h0 : c = 1 := by
    have := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => f ![1, 0] 0) hc
    simpa [T] using this.symm
  have h1 : c = 0 := by
    have := congrArg (fun f : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) => f ![0, 1] 1) hc
    simpa [T] using this.symm
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽] [NeZero (2 : 𝔽)]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (h_inv : ∀ b₁ b₂ : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V,
      LinearMap.toMatrix b₁ b₁ T = LinearMap.toMatrix b₂ b₂ T) : True := by
  have _ := h_inv
  fail_if_success
    (have _ : ¬ (∃ c : 𝔽, T = c • LinearMap.id) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ c : 𝔽, T = c • LinearMap.id) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks.basis_invariance_scalar_operators_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms basis_invariance_scalar_operators_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter4.Checks
