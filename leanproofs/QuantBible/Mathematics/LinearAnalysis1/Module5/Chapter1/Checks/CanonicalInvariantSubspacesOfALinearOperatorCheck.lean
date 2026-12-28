import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.CanonicalInvariantSubspacesOfALinearOperator

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1
  .CanonicalInvariantSubspacesOfALinearOperator
# Markdown Proof: [[Proof of Canonical Invariant Subspaces of a Linear Operator]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the inclusion premise (`U ≤ ker T` or `range T ≤ U`) and exhibits
-- a linear operator and subspace on `ℝ × ℝ` that fails to be invariant.
/--
Demonstrates that without an inclusion condition such as `U ≤ ker T` or
`range T ≤ U`, a subspace need not be invariant under a linear operator.
-/
lemma invariance_sensitivity_counterexample :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) (U : Submodule ℝ (ℝ × ℝ)),
      ¬ (∀ u ∈ U, T u ∈ U) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (p.2, p.1)
      map_add' := fun p q => by ext <;> simp
      map_smul' := fun c p => by ext <;> simp }
  let U : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1 : ℝ), (0 : ℝ))}
  refine ⟨T, U, ?_⟩
  intro h_inv
  have h_mem : T (1, 0) ∈ U := h_inv (1, 0) (Submodule.subset_span rfl)
  rw [Submodule.mem_span_singleton] at h_mem
  rcases h_mem with ⟨c, hc⟩
  have h_snd : (1 : ℝ) = 0 := by
    have := congr_arg Prod.snd hc
    simpa [T] using this.symm
  norm_num at h_snd

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (U : Submodule 𝔽 V)
    (h_le : U ≤ LinearMap.ker T) : True := by
  let _ := (T, U)
  have _ := h_le
  fail_if_success
    (have _ : ¬ (∀ u ∈ U, T u ∈ U) := by simp)
  fail_if_success
    (have _ : ¬ (∀ u ∈ U, T u ∈ U) := by assumption)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.invariance_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invariance_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
