import QuantBible.Mathematics.LinearAnalysis1.Module1.Chapter3.ArbitraryIntersectionsOfSubspaces
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module1.Chapter3.ArbitraryIntersectionsOfSubspaces
# Markdown Proof: [[Proof of Arbitrary Intersections of Subspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the subspace hypothesis (replacing `Submodule ℝ ℝ` with arbitrary subsets `Set ℝ`)
-- and exhibits a concrete non-empty indexed family whose intersection is not a subspace.
/--
Demonstrates that requiring each `U α` to be a subspace is necessary: taking
the non-empty family `U : Fin 2 → Set ℝ` defined by `U _ = {1}` produces an
intersection that does not contain `0`, so no `Submodule ℝ ℝ` has that carrier.
-/
lemma arbitrary_intersections_of_subspaces_sensitivity_counterexample :
    ∃ (I : Type) (_ : Nonempty I) (U : I → Set ℝ),
      ¬ ∃ W : Submodule ℝ ℝ, (W : Set ℝ) = ⋂ α : I, U α := by
  refine ⟨Fin 2, ⟨0⟩, fun _ => {1}, ?_⟩
  rintro ⟨W, hW⟩
  have h0_mem : (0 : ℝ) ∈ ⋂ α : Fin 2, ({1} : Set ℝ) := by
    rw [← hW]
    exact W.zero_mem
  have h0_eq : (0 : ℝ) = 1 := Set.mem_iInter.mp h0_mem 0
  norm_num at h0_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {I : Type*}
    (h_nonempty : Nonempty I)
    (U : I → Submodule F V) : True := by
  have _ := h_nonempty
  have _ := U
  fail_if_success
    (have _ : ¬ ∃ W : Submodule F V, (W : Set V) = ⋂ α : I, (U α : Set V) := by aesop)
  fail_if_success
    (have _ : ¬ ∃ W : Submodule F V, (W : Set V) = ⋂ α : I, (U α : Set V) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module1.Chapter3.Checks.arbitrary_intersections_of_subspaces_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms arbitrary_intersections_of_subspaces_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module1.Chapter3.Checks
