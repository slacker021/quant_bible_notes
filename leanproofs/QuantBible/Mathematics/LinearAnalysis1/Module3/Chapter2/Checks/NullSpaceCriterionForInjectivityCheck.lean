import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.NullSpaceCriterionForInjectivity

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Checks for Null-Space Criterion for Injectivity
# Markdown Proof: [[Proof of Null-Space Criterion for Injectivity]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

/--
Hypothesis-sensitivity counterexample: dropping linearity breaks the null-space criterion.
The squaring map `f x = x ^ 2` on `ℝ` satisfies `f x = 0 ↔ x = 0`, yet fails to be injective
because `f (-1) = f 1` while `(-1 : ℝ) ≠ 1`.
-/
lemma non_linear_trivial_zero_set_not_injective :
    ∃ (f : ℝ → ℝ),
      (∀ x : ℝ, f x = 0 ↔ x = 0) ∧
      ¬ Function.Injective f := by
  refine ⟨fun x => x ^ 2, ?_, ?_⟩
  · intro x
    exact sq_eq_zero_iff
  · intro h_inj
    have h_eq : (-1 : ℝ) ^ 2 = (1 : ℝ) ^ 2 := by norm_num
    have h_contra : (-1 : ℝ) = 1 := h_inj h_eq
    have h_two_eq_zero : (2 : ℝ) = 0 := by
      have h_add : (1 : ℝ) + 1 = (-1 : ℝ) + 1 := congrArg (· + 1) h_contra.symm
      rw [neg_add_cancel, one_add_one_eq_two] at h_add
      exact h_add
    exact two_ne_zero h_two_eq_zero

/--
Poison-pill smoke test: confirms that standard automated tactics cannot derive the negation
of `null_space_criterion_for_injectivity` from its ambient hypotheses.
-/
example
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    Function.Injective T ↔ LinearMap.ker T = ⊥ := by
  fail_if_success exact absurd (null_space_criterion_for_injectivity T)
  exact null_space_criterion_for_injectivity T

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.non_linear_trivial_zero_set_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms non_linear_trivial_zero_set_not_injective

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
