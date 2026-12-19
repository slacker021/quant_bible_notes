import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.FundamentalContractOfOrderedCoordinates

/-!
# Audit File for: FundamentalContractOfOrderedCoordinates
# Markdown Proof: [[Proof of the Fundamental Contract of Ordered Coordinates]]
# Purpose: Kernel-checked counterexample for unordered pairs and automated-solver smoke test.
-/

set_option linter.style.header false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks

-- Audit 1: Kernel-Checked Structural Counterexample
-- Demonstrates that unordered pairs `{x, y}` fail the ordered coordinate contract,
-- confirming that the asymmetric Kuratowski nesting is essential.
/--
Demonstrates that unordered pairs do not satisfy the ordered coordinate contract by exhibiting
distinct natural numbers whose unordered pairs are equal.
-/
lemma unordered_pair_contract_counterexample :
    ∃ (x y u v : ℕ),
      ({x, y} : Set ℕ) = {u, v} ∧ ¬ (x = u ∧ y = v) := by
  refine ⟨0, 1, 1, 0, Set.pair_comm 0 1, ?_⟩
  rintro ⟨h01, _⟩
  exact Nat.zero_ne_one h01

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive the negation of the theorem.
example
    {α : Type*}
    (x y u v : α) : True := by
  have _ := (x, y, u, v)
  fail_if_success
    (have _ : ¬ (KuratowskiPair x y = KuratowskiPair u v ↔ x = u ∧ y = v) := by aesop)
  fail_if_success
    (have _ : ¬ (KuratowskiPair x y = KuratowskiPair u v ↔ x = u ∧ y = v) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks.unordered_pair_contract_counterexample' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms unordered_pair_contract_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module1.Chapter3.Checks
