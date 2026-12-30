import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.AlternativeCharacterizationsOfTheOperatorNorm

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.AlternativeCharacterizationsOfTheOperatorNorm
# Markdown Proof: [[Proof of Alternative Characterizations of the Operator Norm]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `[Nontrivial V]` premise (taking `V = EuclideanSpace ℝ (Fin 0)`, `dim V = 0`).
-- Shows that the unit sphere is empty and Part 3 has no smallest real constant `c : ℝ`.
/--
Demonstrates that removing the nontriviality premise (`dim V ≥ 1`) admits the
zero-dimensional space `EuclideanSpace ℝ (Fin 0)` where the unit sphere is empty and
the set of Lipschitz constants `{c : ℝ | ∀ v, ‖T v‖ ≤ c * ‖v‖}` has no least element.
-/
lemma alternative_characterizations_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)),
      (¬ ∃ u : EuclideanSpace ℝ (Fin 0), ‖u‖ = 1) ∧
      (¬ IsLeast {c : ℝ | ∀ v : EuclideanSpace ℝ (Fin 0), ‖T v‖ ≤ c * ‖v‖} ‖T‖) := by
  refine ⟨0, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hu0 : u = 0 := Subsingleton.elim u 0
    rw [hu0, norm_zero] at hu
    norm_num at hu
  · intro h_least
    have h_mem : (-1 : ℝ) ∈ {c : ℝ | ∀ v : EuclideanSpace ℝ (Fin 0), ‖(0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0)) v‖ ≤ c * ‖v‖} := by
      intro v
      have hv0 : v = 0 := Subsingleton.elim v 0
      simp [hv0]
    have h_le : ‖(0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0))‖ ≤ (-1 : ℝ) :=
      h_least.2 h_mem
    have h_norm : ‖(0 : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin 0))‖ = 0 := norm_zero
    linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 V W : Type*}
    [RCLike 𝕜]
    [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [Nontrivial V]
    [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (T : V →L[𝕜] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ (IsLeast {c : ℝ | ∀ v : V, ‖T v‖ ≤ c * ‖v‖} ‖T‖) := by aesop)
  fail_if_success
    (have _ : ¬ (IsLeast {c : ℝ | ∀ v : V, ‖T v‖ ≤ c * ‖v‖} ‖T‖) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks.alternative_characterizations_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alternative_characterizations_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.Checks
