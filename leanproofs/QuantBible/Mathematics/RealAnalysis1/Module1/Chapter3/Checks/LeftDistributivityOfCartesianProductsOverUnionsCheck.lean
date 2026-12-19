import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.LeftDistributivityOfCartesianProductsOverUnions

/-!
# Audit File for: LeftDistributivityOfCartesianProductsOverUnions
# Markdown Proof: [[Proof of the Left-Distributivity of Cartesian Products Over Unions]]
# Purpose: Kernel-checked structural counterexample and automated-solver smoke test.
-/

set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Structural Counterexample
-- Demonstrates that when the second factor is not held fixed, union does not distribute
-- across both factors simultaneously: `(X ×ˢ Y) ∪ (Z ×ˢ W) ≠ (X ∪ Z) ×ˢ (Y ∪ W)` in general.
/--
Demonstrates that allowing distinct second factors `Y ≠ W` breaks the union-product identity.
-/
lemma simultaneous_union_product_counterexample :
    ∃ (X Z Y W : Set ℕ),
      (X ×ˢ Y) ∪ (Z ×ˢ W) ≠ (X ∪ Z) ×ˢ (Y ∪ W) := by
  refine ⟨{0}, {1}, {0}, {1}, ?_⟩
  intro h_eq
  have h_mem : (0, 1) ∈ (({0} : Set ℕ) ∪ {1}) ×ˢ (({0} : Set ℕ) ∪ {1}) :=
    ⟨Or.inl (Set.mem_singleton 0), Or.inr (Set.mem_singleton 1)⟩
  rw [← h_eq] at h_mem
  rcases h_mem with ⟨_, h10⟩ | ⟨h01, _⟩
  · exact Nat.one_ne_zero (Set.mem_singleton_iff.mp h10)
  · exact Nat.zero_ne_one (Set.mem_singleton_iff.mp h01)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {α β : Type*}
    (X Z : Set α)
    (Y : Set β) : True := by
  have _ := (X, Z, Y)
  fail_if_success
    (have _ : ¬ ((X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y) := by aesop)
  fail_if_success
    (have _ : ¬ ((X ×ˢ Y) ∪ (Z ×ˢ Y) = (X ∪ Z) ×ˢ Y) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks.simultaneous_union_product_counterexample' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms simultaneous_union_product_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks
