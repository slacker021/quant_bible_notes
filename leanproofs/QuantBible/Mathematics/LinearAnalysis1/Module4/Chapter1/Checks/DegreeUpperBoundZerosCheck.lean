import QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.DegreeUpperBoundZeros
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Rat.Init

/-!
# Audit File for: DegreeUpperBoundZeros
# Markdown Proof: [[Proof of Degree Upper Bound on Polynomial Zeros]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (the zero polynomial `p = 0`
  over `ℚ` has infinitely many roots) showing the positive-degree hypothesis is essential.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks

open Polynomial

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops `h_pos : 1 ≤ m` (allowing `p = 0`) and shows `p = 0` over `ℚ` has infinitely many roots.
/--
Demonstrates that removing the positive-degree premise (allowing the zero polynomial `p = 0`)
causes the root set over `ℚ` to be infinite, violating any finite degree bound.
-/
lemma zero_polynomial_infinite_roots_counterexample :
    ∃ (p : Polynomial ℚ),
      p = 0 ∧
      Set.Infinite {x : ℚ | p.eval x = 0} := by
  refine ⟨0, rfl, ?_⟩
  have h_eq : {x : ℚ | (0 : Polynomial ℚ).eval x = 0} = Set.univ := by
    ext x
    simp
  rw [h_eq]
  have : Infinite ℚ := Infinite.of_injective Nat.cast Nat.cast_injective
  exact Set.infinite_univ

-- Audit 2: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks.zero_polynomial_infinite_roots_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_polynomial_infinite_roots_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module4.Chapter1.Checks
