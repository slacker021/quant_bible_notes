import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.CodimensionOneHyperplanes

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.CodimensionOneHyperplanes
# Markdown Proof: [[Proof of Codimension-One Characterization of Hyperplanes]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that dropping the nonzero premise `φ ≠ 0` in Proposition 1 admits
the zero functional on `Fin 2 → ℝ`, whose quotient space `V ⧸ ker φ` has
dimension `0` rather than `1`.
-/
lemma codimension_one_sensitivity_counterexample :
    ∃ (φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ),
      ¬ (Module.finrank ℝ ((Fin 2 → ℝ) ⧸ LinearMap.ker φ) = 1) := by
  refine ⟨0, ?_⟩
  rw [LinearMap.ker_zero]
  have : Subsingleton ((Fin 2 → ℝ) ⧸ (⊤ : Submodule ℝ (Fin 2 → ℝ))) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  simp [Module.finrank_zero_of_subsingleton]

/--
Demonstrates that dropping the codimension-one premise `finrank (V ⧸ U) = 1` in
Proposition 2 admits the full subspace `U = ⊤`, which cannot be the kernel of
any nonzero linear functional.
-/
lemma nonzero_functional_sensitivity_counterexample :
    ∃ (U : Submodule ℝ (Fin 2 → ℝ)),
      ¬ (∃ φ : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, φ ≠ 0 ∧ LinearMap.ker φ = U) := by
  refine ⟨⊤, ?_⟩
  rintro ⟨φ, h_ne, h_ker⟩
  apply h_ne
  apply LinearMap.ext
  intro v
  have h_mem : v ∈ LinearMap.ker φ := by
    rw [h_ker]
    trivial
  exact LinearMap.mem_ker.mp h_mem

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (φ : V →ₗ[𝔽] 𝔽)
    (h_ne : φ ≠ 0) : True := by
  have _ := h_ne
  fail_if_success
    (have _ : ¬ (Module.finrank 𝔽 (V ⧸ LinearMap.ker φ) = 1) := by aesop)
  fail_if_success
    (have _ : ¬ (Module.finrank 𝔽 (V ⧸ LinearMap.ker φ) = 1) := by linarith)
  trivial

example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U : Submodule 𝔽 V)
    (h_rank : Module.finrank 𝔽 (V ⧸ U) = 1) : True := by
  have _ := h_rank
  fail_if_success
    (have _ : ¬ (∃ φ : V →ₗ[𝔽] 𝔽, φ ≠ 0 ∧ LinearMap.ker φ = U) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ φ : V →ₗ[𝔽] 𝔽, φ ≠ 0 ∧ LinearMap.ker φ = U) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks.codimension_one_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms codimension_one_sensitivity_counterexample

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks.nonzero_functional_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonzero_functional_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.Checks
