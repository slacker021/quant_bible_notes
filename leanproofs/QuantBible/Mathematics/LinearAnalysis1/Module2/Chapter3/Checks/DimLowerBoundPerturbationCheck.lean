import QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter3.DimLowerBoundPerturbation
import Mathlib.Tactic.Linarith

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module2.Chapter3.DimLowerBoundPerturbation
# Markdown Proof: [[Proof of Dimension Lower Bound under Common-Vector Perturbation]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing linear independence of `v` admits a concrete model in `ℝ²`
where `m = 2 ≥ 1`, yet `dim(span(v₁ + w, v₂ + w)) = 0 < 1 = m - 1`.
-/
lemma dim_lower_bound_perturbation_sensitivity_counterexample :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (w : Fin 2 → ℝ),
      1 ≤ (2 : ℕ) ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range (fun i => v i + w))) < 2 - 1 := by
  let v : Fin 2 → Fin 2 → ℝ := fun _ => 0
  let w : Fin 2 → ℝ := 0
  refine ⟨v, w, by norm_num, ?_⟩
  have h_range : Set.range (fun i => v i + w) = {0} := by
    ext x
    simp [v, w]
  rw [h_range, Submodule.span_zero_singleton, finrank_bot]
  norm_num

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    (hm : 1 ≤ m)
    (v : Fin m → V)
    (w : V)
    (h_indep : LinearIndependent F v) : True := by
  have _ := hm
  have _ := w
  have _ := h_indep
  fail_if_success
    (have _ :
        Module.finrank F (Submodule.span F (Set.range (fun i => v i + w))) < m - 1 := by
      aesop)
  fail_if_success
    (have _ :
        Module.finrank F (Submodule.span F (Set.range (fun i => v i + w))) < m - 1 := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.Checks.dim_lower_bound_perturbation_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dim_lower_bound_perturbation_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module2.Chapter3.Checks
