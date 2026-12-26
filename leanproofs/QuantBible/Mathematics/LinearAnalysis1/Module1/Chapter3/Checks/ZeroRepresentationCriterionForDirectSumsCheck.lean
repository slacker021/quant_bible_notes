import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.ZeroRepresentationCriterionForDirectSums
import Mathlib.Tactic.Linarith

/-!
# Audit File for:
  QuantBible.LinearAnalysis1.Module1.Chapter3.ZeroRepresentationCriterionForDirectSums
# Markdown Proof: [[Proof of Zero-Representation Criterion for Direct Sums]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that removing the zero-representation hypothesis admits two identical
-- non-trivial subspaces (U₁ = U₂ = ⊤) of ℝ where representations are not unique.
/--
Demonstrates that without the zero-representation hypothesis, a sum of two subspaces of `ℝ`
can fail to be a direct sum because `1 + (-1) = 0` yields a non-trivial representation of `0`.
-/
lemma zero_representation_criterion_sensitivity_counterexample :
    ∃ (U : Fin 2 → Submodule ℝ ℝ),
      ¬ (∀ (v u : ∀ k : Fin 2, U k),
          (∑ k : Fin 2, (v k : ℝ)) = (∑ k : Fin 2, (u k : ℝ)) →
          ∀ k : Fin 2, (v k : ℝ) = (u k : ℝ)) := by
  let U : Fin 2 → Submodule ℝ ℝ := fun _ => ⊤
  refine ⟨U, ?_⟩
  intro h_uniq
  let v : ∀ k : Fin 2, U k := fun
    | 0 => ⟨1, Submodule.mem_top⟩
    | 1 => ⟨-1, Submodule.mem_top⟩
  let u : ∀ k : Fin 2, U k := fun _ => ⟨0, Submodule.mem_top⟩
  have h_sum : (∑ k : Fin 2, (v k : ℝ)) = (∑ k : Fin 2, (u k : ℝ)) := by
    simp [Fin.sum_univ_two, v, u]
  have h_eq0 : (v 0 : ℝ) = (u 0 : ℝ) := h_uniq v u h_sum 0
  norm_num [v, u] at h_eq0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (U : Fin m → Submodule F V) : True := by
  have _ := U
  fail_if_success
    (have _ :
        ¬ ((∀ (v u : ∀ k : Fin m, U k),
              (∑ k : Fin m, (v k : V)) = (∑ k : Fin m, (u k : V)) →
              ∀ k : Fin m, (v k : V) = (u k : V)) ↔
            (∀ (w : ∀ k : Fin m, U k),
              (∑ k : Fin m, (w k : V)) = 0 →
              ∀ k : Fin m, (w k : V) = 0)) := by aesop)
  fail_if_success
    (have _ :
        ¬ ((∀ (v u : ∀ k : Fin m, U k),
              (∑ k : Fin m, (v k : V)) = (∑ k : Fin m, (u k : V)) →
              ∀ k : Fin m, (v k : V) = (u k : V)) ↔
            (∀ (w : ∀ k : Fin m, U k),
              (∑ k : Fin m, (w k : V)) = 0 →
              ∀ k : Fin m, (w k : V) = 0)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.Checks.zero_representation_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_representation_criterion_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module1.Chapter3.Checks
