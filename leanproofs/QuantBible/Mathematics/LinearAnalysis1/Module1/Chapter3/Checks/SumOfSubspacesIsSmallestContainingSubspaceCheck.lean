import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.SumOfSubspacesIsSmallestContainingSubspace

/-!
# Audit File: SumOfSubspacesIsSmallestContainingSubspace
# Markdown Proof: [[Proof that Sum of Subspaces is the Smallest Containing Subspace]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the containment premise `∀ k, U k ≤ W` and exhibits a concrete model
-- where `subspaceSum U ≤ W` fails.
/--
Demonstrates that removing the premise `∀ k, U k ≤ W` admits a concrete family
of subspaces of `ℝ` whose sum is not contained in the zero subspace `⊥`.
-/
lemma sum_of_subspaces_sensitivity_counterexample :
    ∃ (m : ℕ) (U : Fin m → Submodule ℝ ℝ) (W : Submodule ℝ ℝ),
      0 < m ∧
      ¬ (∀ k : Fin m, U k ≤ W) ∧
      ¬ (subspaceSum U ≤ W) := by
  refine ⟨2, fun _ => (⊤ : Submodule ℝ ℝ), ⊥, by norm_num, ?_, ?_⟩
  · intro h_all
    have h_one : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := h_all 0 (by trivial)
    simp at h_one
  · intro h_le
    have h_one_in_sum : (1 : ℝ) ∈ subspaceSum (fun _ : Fin 2 => (⊤ : Submodule ℝ ℝ)) := by
      refine ⟨fun k => if k = 0 then (1 : ℝ) else 0, ?_, ?_⟩
      · intro k
        trivial
      · simp [Finset.sum_ite_eq']
    have h_one_in_bot : (1 : ℝ) ∈ (⊥ : Submodule ℝ ℝ) := h_le h_one_in_sum
    simp at h_one_in_bot

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (m : ℕ)
    (h_pos : 0 < m)
    (U : Fin m → Submodule 𝔽 V) : True := by
  have _ := h_pos
  have _ := U
  fail_if_success
    (have _ : ¬ ((∀ j : Fin m, U j ≤ subspaceSum U) ∧
        (∀ W : Submodule 𝔽 V, (∀ k : Fin m, U k ≤ W) → subspaceSum U ≤ W)) := by aesop)
  fail_if_success
    (have _ : ¬ ((∀ j : Fin m, U j ≤ subspaceSum U) ∧
        (∀ W : Submodule 𝔽 V, (∀ k : Fin m, U k ≤ W) → subspaceSum U ≤ W)) := by omega)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks.sum_of_subspaces_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_of_subspaces_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.Checks
