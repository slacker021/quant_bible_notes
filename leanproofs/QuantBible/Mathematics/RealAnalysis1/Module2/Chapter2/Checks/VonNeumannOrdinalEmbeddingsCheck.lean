import Aesop
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.VonNeumannOrdinalEmbeddings

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.VonNeumannOrdinalEmbeddings
# Markdown Proof: [[Proof of Von-Neumann Ordinal Embeddings]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

universe u

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the non-emptiness premise `X ≠ ∅` from
`von_neumann_well_ordering` admits `X = ∅`, which consists vacuously of ordinals
yet possesses no minimal element.
-/
lemma von_neumann_well_ordering_empty_counterexample :
    ∃ X : ZFSet.{u},
      (∀ x ∈ X, x.IsOrdinal) ∧
      ¬ (∃ x_min ∈ X, ∀ x ∈ X, x_min ∈ x ∨ x_min = x) := by
  refine ⟨∅, fun x hx => False.elim (ZFSet.notMem_empty x hx), ?_⟩
  rintro ⟨x_min, hx_min, _⟩
  exact ZFSet.notMem_empty x_min hx_min

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (X : ZFSet.{u})
    (hX_ne : X ≠ ∅)
    (hX_ord : ∀ x ∈ X, x.IsOrdinal) : True := by
  have _ := hX_ne
  have _ := hX_ord
  fail_if_success (have _ : ¬ (∃ x_min ∈ X, ∀ x ∈ X, x_min ∈ x ∨ x_min = x) := by aesop)
  fail_if_success (have _ : ¬ (∃ x_min ∈ X, ∀ x ∈ X, x_min ∈ x ∨ x_min = x) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.von_neumann_well_ordering_empty_counterexample' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms von_neumann_well_ordering_empty_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
