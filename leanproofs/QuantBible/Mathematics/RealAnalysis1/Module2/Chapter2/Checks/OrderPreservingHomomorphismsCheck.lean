import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.OrderPreservingHomomorphisms

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.OrderPreservingHomomorphisms
# Markdown Proof: [[Proof of Properties of Order-Preserving Homomorphisms]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Demonstrates that removing the non-triviality premise `∃ x₀, f x₀ ≠ 0` from
`order_hom_preserves_identities` admits the identically zero map `f := fun _ => 0`,
which preserves addition, multiplication, and weak order yet violates `f 1 = 1`.
-/
lemma order_hom_zero_map_counterexample :
    ∃ f : ℝ → ℝ,
      (∀ x y : ℝ, f (x + y) = f x + f y) ∧
      (∀ x y : ℝ, f (x * y) = f x * f y) ∧
      (∀ x y : ℝ, x ≤ y → f x ≤ f y) ∧
      f 1 ≠ 1 := by
  refine ⟨fun _ => 0, fun _ _ => by ring, fun _ _ => by ring, fun _ _ _ => le_rfl, by norm_num⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    {R R' : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Field R'] [LinearOrder R'] [IsStrictOrderedRing R']
    (f : R → R')
    (h_nontriv : ∃ x₀ : R, f x₀ ≠ 0)
    (h_add : ∀ x y : R, f (x + y) = f x + f y)
    (h_mul : ∀ x y : R, f (x * y) = f x * f y)
    (h_mono : ∀ x y : R, x ≤ y → f x ≤ f y) : True := by
  have _ := h_nontriv
  have _ := h_add
  have _ := h_mul
  have _ := h_mono
  fail_if_success (have _ : ¬ (f 0 = 0 ∧ f 1 = 1 ∧ ∀ x : R, f (-x) = -f x) := by aesop)
  fail_if_success (have _ : ¬ (f 0 = 0 ∧ f 1 = 1 ∧ ∀ x : R, f (-x) = -f x) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.order_hom_zero_map_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_hom_zero_map_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
