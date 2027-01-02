import QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter1.DirectSumDecompositionSymmetricAlternating
import Mathlib.Algebra.Field.ZMod

/-!
# Audit File for: DirectSumDecompositionSymmetricAlternating
# Markdown Proof:
  [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module9.Chapter1.Checks

open QuantBible.LinearAnalysis1.Module9.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the characteristic guard `(2 : F) ≠ 0` by working over `ZMod 2`.
/--
Demonstrates that removing the hypothesis `(2 : F) ≠ 0` causes the direct-sum
decomposition to fail: over `ZMod 2` on `Fin 2 → ZMod 2`, the nonzero bilinear
form `β u w = u 0 * w 1 + u 1 * w 0` is both symmetric and alternating.
-/
lemma direct_sum_sym_alt_char_two_counterexample :
    ¬ IsCompl (symBilinSubmodule (ZMod 2) (Fin 2 → ZMod 2))
        (altBilinSubmodule (ZMod 2) (Fin 2 → ZMod 2)) := by
  let β : LinearMap.BilinForm (ZMod 2) (Fin 2 → ZMod 2) :=
    LinearMap.mk₂ (ZMod 2) (fun u w => u 0 * w 1 + u 1 * w 0)
      (by intro u₁ u₂ w; simp; ring)
      (by intro c u w; simp; ring)
      (by intro u w₁ w₂; simp; ring)
      (by intro c u w; simp; ring)
  have h_sym : β ∈ symBilinSubmodule (ZMod 2) (Fin 2 → ZMod 2) := by
    intro u w
    change u 0 * w 1 + u 1 * w 0 = w 0 * u 1 + w 1 * u 0
    ring
  have h_alt : β ∈ altBilinSubmodule (ZMod 2) (Fin 2 → ZMod 2) := by
    intro v
    change v 0 * v 1 + v 1 * v 0 = 0
    calc
      v 0 * v 1 + v 1 * v 0 = (2 : ZMod 2) * (v 0 * v 1) := by ring
      _ = 0 := by
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2, zero_mul]
  have h_ne_zero : β ≠ 0 := by
    intro h_zero
    have h_eval : β (Pi.single 0 1) (Pi.single 1 1) = 0 := by
      rw [h_zero]
      simp
    have h_one : β (Pi.single 0 1) (Pi.single 1 1) = 1 := by
      change (Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) 0 *
          (Pi.single 1 (1 : ZMod 2) : Fin 2 → ZMod 2) 1 +
          (Pi.single 0 (1 : ZMod 2) : Fin 2 → ZMod 2) 1 *
          (Pi.single 1 (1 : ZMod 2) : Fin 2 → ZMod 2) 0 = 1
      simp
    rw [h_one] at h_eval
    exact one_ne_zero h_eval
  intro h_compl
  have h_disj := h_compl.disjoint
  rw [Submodule.disjoint_def] at h_disj
  exact h_ne_zero (h_disj β h_sym h_alt)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]
    (h_char : (2 : F) ≠ 0) : True := by
  have _ := h_char
  fail_if_success
    (have _ : ¬ IsCompl (symBilinSubmodule F V) (altBilinSubmodule F V) := by aesop)
  fail_if_success
    (have _ : ¬ IsCompl (symBilinSubmodule F V) (altBilinSubmodule F V) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module9.Chapter1.Checks.direct_sum_sym_alt_char_two_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_sym_alt_char_two_counterexample

end QuantBible.LinearAnalysis1.Module9.Chapter1.Checks
