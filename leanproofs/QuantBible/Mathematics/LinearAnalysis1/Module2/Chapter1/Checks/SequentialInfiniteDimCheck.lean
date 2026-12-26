import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.SequentialInfiniteDim

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.SequentialInfiniteDim
# Markdown Proof: [[Proof of Sequential Characterization of Infinite-Dimensional Vector Spaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the infinite-dimensionality premise and exhibits the concrete finite-dimensional
-- vector space `ℝ` over `ℝ`, where no sequence has all finite initial segments independent.
/--
Demonstrates that removing the infinite-dimensionality assumption allows the concrete
vector space `ℝ` over `ℝ`, for which the sequential linear independence condition fails.
-/
lemma sequential_infinite_dim_sensitivity_counterexample :
    Module.Finite ℝ ℝ ∧
      ¬ (∃ v : ℕ → ℝ, ∀ m : ℕ, LinearIndependent ℝ (fun i : Fin m => v i)) := by
  constructor
  · infer_instance
  · intro h_seq
    have h_inf : ¬ Module.Finite ℝ ℝ := (sequential_infinite_dim (F := ℝ) (V := ℝ)).mpr h_seq
    exact h_inf inferInstance

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (h_inf : ¬ Module.Finite F V) : True := by
  have _ := h_inf
  fail_if_success
    (have _ : ¬ (∃ v : ℕ → V, ∀ m : ℕ, LinearIndependent F (fun i : Fin m => v i)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ v : ℕ → V, ∀ m : ℕ, LinearIndependent F (fun i : Fin m => v i)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks.sequential_infinite_dim_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sequential_infinite_dim_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.Checks
