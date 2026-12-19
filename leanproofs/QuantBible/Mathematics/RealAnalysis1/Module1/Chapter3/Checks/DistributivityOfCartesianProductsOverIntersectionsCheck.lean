import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.DistributivityOfCartesianProductsOverIntersections

/-!
# Audit File for: DistributivityOfCartesianProductsOverIntersections
# Markdown Proof: [[Proof of the Distributivity of Cartesian Products Over Intersections]]
# Purpose: Kernel-checked structural counterexample and automated-solver smoke test.
-/

set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Structural Counterexample
-- Demonstrates that replacing intersection with union fails the bilateral distributivity law.
/--
Demonstrates that bilateral distributivity fails when intersection is replaced by union.
-/
lemma union_bilateral_distributivity_counterexample :
    ∃ (X X' Y Y' : Set ℕ),
      (X ×ˢ Y) ∪ (X' ×ˢ Y') ≠ (X ∪ X') ×ˢ (Y ∪ Y') := by
  refine ⟨{0}, {1}, {2}, {3}, ?_⟩
  intro h_eq
  have h_mem : (0, 3) ∈ (({0} : Set ℕ) ∪ {1}) ×ˢ (({2} : Set ℕ) ∪ {3}) :=
    ⟨Or.inl (Set.mem_singleton 0), Or.inr (Set.mem_singleton 3)⟩
  rw [← h_eq] at h_mem
  rcases h_mem with ⟨_, h32⟩ | ⟨h01, _⟩
  · exact absurd (Set.mem_singleton_iff.mp h32) (by decide)
  · exact Nat.zero_ne_one (Set.mem_singleton_iff.mp h01)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {α β : Type*}
    (X X' : Set α)
    (Y Y' : Set β) : True := by
  have _ := (X, X', Y, Y')
  fail_if_success
    (have _ : ¬ ((X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y')) := by aesop)
  fail_if_success
    (have _ : ¬ ((X ×ˢ Y) ∩ (X' ×ˢ Y') = (X ∩ X') ×ˢ (Y ∩ Y')) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks.union_bilateral_distributivity_counterexample' does not depend on any axioms
-/
#guard_msgs in
#print axioms union_bilateral_distributivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks
