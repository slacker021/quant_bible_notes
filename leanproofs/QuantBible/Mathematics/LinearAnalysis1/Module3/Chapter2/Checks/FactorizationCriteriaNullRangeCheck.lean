import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.FactorizationCriteriaNullRange

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Checks for Factorization Criteria via Null-Space and Range Inclusions
# Markdown Proof: [[Proof of Factorization Criteria via Null-Space and Range Inclusions]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

/--
Hypothesis-sensitivity counterexample for Proposition 1: dropping `ker S ≤ ker T` breaks
left-factorization `T = E ∘ S`. On `ℝ`, with `S = 0` and `T = id`, no `E : ℝ →ₗ[ℝ] ℝ`
satisfies `T = E.comp S`.
-/
lemma no_null_space_inclusion_no_left_factorization :
    ∃ (S T : ℝ →ₗ[ℝ] ℝ),
      ¬ (LinearMap.ker S ≤ LinearMap.ker T) ∧
      ¬ (∃ E : ℝ →ₗ[ℝ] ℝ, T = E.comp S) := by
  refine ⟨0, LinearMap.id, ?_, ?_⟩
  · intro h_ker
    have h_mem : (1 : ℝ) ∈ LinearMap.ker (0 : ℝ →ₗ[ℝ] ℝ) := by simp
    have h_zero : (1 : ℝ) = 0 := h_ker h_mem
    exact one_ne_zero h_zero
  · rintro ⟨E, h_eq⟩
    have h1 := congrArg (fun f : ℝ →ₗ[ℝ] ℝ => f 1) h_eq
    simp at h1

/--
Hypothesis-sensitivity counterexample for Proposition 2: dropping `range S ≤ range T` breaks
right-factorization `S = T ∘ E`. On `ℝ`, with `S = id` and `T = 0`, no `E : ℝ →ₗ[ℝ] ℝ`
satisfies `S = T.comp E`.
-/
lemma no_range_inclusion_no_right_factorization :
    ∃ (S T : ℝ →ₗ[ℝ] ℝ),
      ¬ (LinearMap.range S ≤ LinearMap.range T) ∧
      ¬ (∃ E : ℝ →ₗ[ℝ] ℝ, S = T.comp E) := by
  refine ⟨LinearMap.id, 0, ?_, ?_⟩
  · intro h_range
    have h_mem : (1 : ℝ) ∈ LinearMap.range (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := ⟨1, rfl⟩
    obtain ⟨v, hv⟩ := h_range h_mem
    simp at hv
  · rintro ⟨E, h_eq⟩
    have h1 := congrArg (fun f : ℝ →ₗ[ℝ] ℝ => f 1) h_eq
    simp at h1

/--
Poison-pill smoke tests for `factorization_via_null_space_inclusion` and
`factorization_via_range_inclusion`.
-/
example
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    [FiniteDimensional 𝔽 W]
    (S T : V →ₗ[𝔽] W) :
    LinearMap.ker S ≤ LinearMap.ker T ↔ ∃ E : W →ₗ[𝔽] W, T = E.comp S := by
  fail_if_success exact absurd (factorization_via_null_space_inclusion S T)
  exact factorization_via_null_space_inclusion S T

example
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    [FiniteDimensional 𝔽 V]
    (S T : V →ₗ[𝔽] W) :
    LinearMap.range S ≤ LinearMap.range T ↔ ∃ E : V →ₗ[𝔽] V, S = T.comp E := by
  fail_if_success exact absurd (factorization_via_range_inclusion S T)
  exact factorization_via_range_inclusion S T

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.no_null_space_inclusion_no_left_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_null_space_inclusion_no_left_factorization

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.no_range_inclusion_no_right_factorization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_range_inclusion_no_right_factorization

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
