import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.SpanSmallestSubspace

/-!
# Audit File: SpanSmallestSubspace
# Markdown Proof: [[Proof that Span is the Smallest Containing Subspace]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the containment premise `∀ k, v k ∈ W` and exhibits a concrete model
-- where `spanSubmodule v ≤ W` fails.
/--
Demonstrates that removing the premise `∀ k, v k ∈ W` admits a concrete list
in `ℝ` whose span is not contained in the zero subspace `⊥`.
-/
lemma span_smallest_subspace_sensitivity_counterexample :
    ∃ (m : ℕ) (v : Fin m → ℝ) (W : Submodule ℝ ℝ),
      0 < m ∧
      ¬ (∀ k : Fin m, v k ∈ W) ∧
      ¬ (spanSubmodule ℝ v ≤ W) := by
  refine ⟨1, fun _ => (1 : ℝ), ⊥, by norm_num, ?_, ?_⟩
  · intro h_all
    have h_one : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := h_all 0
    simp at h_one
  · intro h_le
    have h_one_in_span : (1 : ℝ) ∈ spanSubmodule ℝ (fun _ : Fin 1 => (1 : ℝ)) :=
      (span_is_smallest_containing_subspace 1 (fun _ : Fin 1 => (1 : ℝ))).1 0
    have h_one_in_bot : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := h_le h_one_in_span
    simp at h_one_in_bot

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (m : ℕ)
    (v : Fin m → V) : True := by
  have _ := v
  fail_if_success
    (have _ : ¬ ((∀ j : Fin m, v j ∈ spanSubmodule 𝔽 v) ∧
        (∀ W : Submodule 𝔽 V, (∀ k : Fin m, v k ∈ W) → spanSubmodule 𝔽 v ≤ W)) := by aesop)
  fail_if_success
    (have _ : ¬ ((∀ j : Fin m, v j ∈ spanSubmodule 𝔽 v) ∧
        (∀ W : Submodule 𝔽 V, (∀ k : Fin m, v k ∈ W) → spanSubmodule 𝔽 v ≤ W)) := by omega)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks.span_smallest_subspace_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms span_smallest_subspace_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks
