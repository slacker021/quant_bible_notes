import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.OneDimensionalInvariantSubspaceCorrespondence

/-!
# Audit File: OneDimensionalInvariantSubspaceCorrespondenceCheck
# Markdown Proof: [[Proof of One-Dimensional Invariant Subspace Correspondence]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the nonzero hypothesis `v ≠ 0` permits the zero vector whose span
is `T`-invariant for the identity operator on `ℝ²` yet fails to have dimension `1`.
-/
lemma one_dimensional_invariant_subspace_sensitivity_counterexample :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v : Fin 2 → ℝ),
      Submodule.map T (Submodule.span ℝ {v}) ≤ Submodule.span ℝ {v} ∧
      Module.finrank ℝ (Submodule.span ℝ {v}) ≠ 1 := by
  refine ⟨LinearMap.id, 0, ?_, ?_⟩
  · simp
  · rw [Submodule.span_zero_singleton, finrank_bot]
    norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 V : Type*} [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (v : V)
    (h_ne : v ≠ 0) : True := by
  let _ := T
  let _ := v
  have _ := h_ne
  fail_if_success
    (have _ : ¬ (Submodule.map T (Submodule.span 𝔽 {v}) ≤ Submodule.span 𝔽 {v} ↔
        ∃ μ : 𝔽, T v = μ • v) := by aesop)
  fail_if_success
    (have _ : ¬ (Submodule.map T (Submodule.span 𝔽 {v}) ≤ Submodule.span 𝔽 {v} ↔
        ∃ μ : 𝔽, T v = μ • v) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.one_dimensional_invariant_subspace_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_dimensional_invariant_subspace_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
