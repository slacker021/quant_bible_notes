import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.VectorSpaceStructureOfLinearMaps

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter1.VectorSpaceStructureOfLinearMaps
# Markdown Proof: [[Proof of Vector Space Structure of the Space of Linear Maps]]
# Purpose: Kernel-checked counterexample showing non-linear maps fail to lie in the linear
  map subspace, and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Non-Linearity Counterexample
/--
Demonstrates that the subspace condition is non-trivial: the constant map `fun _ => 1`
in the ambient function space `ℝ → ℝ` is not linear, as it violates additivity.
-/
lemma constant_one_not_linear_counterexample :
    ∃ f : ℝ → ℝ, ¬ (∀ u v : ℝ, f (u + v) = f u + f v) := by
  refine ⟨fun _ => 1, ?_⟩
  intro h
  have h0 := h 0 0
  norm_num at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (F V W : Type*)
    [Field F]
    [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] : True := by
  fail_if_success
    (have _ : ¬ (∃ L : Submodule F (V → W),
        (L : Set (V → W)) =
          {f : V → W | (∀ u v : V, f (u + v) = f u + f v) ∧
                       (∀ (a : F) (v : V), f (a • v) = a • f v)}) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ L : Submodule F (V → W),
        (L : Set (V → W)) =
          {f : V → W | (∀ u v : V, f (u + v) = f u + f v) ∧
                       (∀ (a : F) (v : V), f (a • v) = a • f v)}) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.Checks.constant_one_not_linear_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms constant_one_not_linear_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter1.Checks
