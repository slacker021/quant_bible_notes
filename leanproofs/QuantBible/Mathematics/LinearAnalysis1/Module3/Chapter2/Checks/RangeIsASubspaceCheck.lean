import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.RangeIsASubspace

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.RangeIsASubspace
# Markdown Proof: [[Proof that the Range Is a Subspace]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops linearity and exhibits a concrete non-linear map `f : ℝ → ℝ × ℝ` whose range
-- fails to contain the additive identity `(0, 0)` and therefore is not a subspace.
/--
Demonstrates that removing linearity admits a concrete function `f : ℝ → ℝ × ℝ`
whose image is not a submodule of `ℝ × ℝ`.
-/
lemma range_is_a_subspace_sensitivity_counterexample :
    ∃ f : ℝ → ℝ × ℝ,
      ¬ ∃ S : Submodule ℝ (ℝ × ℝ), ∀ w : ℝ × ℝ, w ∈ S ↔ ∃ x : ℝ, f x = w := by
  refine ⟨fun x => (x, 1), ?_⟩
  rintro ⟨S, hS⟩
  have h_zero : (0, 0) ∈ S := S.zero_mem
  obtain ⟨x, hx⟩ := (hS (0, 0)).mp h_zero
  have h_snd : (1 : ℝ) = 0 := congrArg Prod.snd hx
  norm_num at h_snd

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) : True := by
  have _ := T
  fail_if_success
    (have _ : ¬ ∃ S : Submodule F W, ∀ w : W, w ∈ S ↔ ∃ v : V, T v = w := by simp)
  fail_if_success
    (have _ : ¬ ∃ S : Submodule F W, ∀ w : W, w ∈ S ↔ ∃ v : V, T v = w := by norm_num)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks.range_is_a_subspace_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_is_a_subspace_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.Checks
