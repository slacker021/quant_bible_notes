import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.WellDefinednessLinearityAndSpectralInclusionOfQuotientOperators

/-!
# Audit File for: WellDefinednessLinearityAndSpectralInclusionOfQuotientOperators
# Markdown Proof: Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators
# Purpose: Kernel-checked hypothesis-sensitivity counterexample (dropping `T`-invariance of `U`)
  and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the `T`-invariance hypothesis `∀ u ∈ U, T u ∈ U` using `T(x₁, x₂) = (0, x₁)` on `ℝ × ℝ`
-- and `U = span{(1, 0)}`: `(1, 0)` and `(0, 0)` share a coset, yet `T(1, 0)` and `T(0, 0)` do not.
/--
Demonstrates that removing `T`-invariance of `U` allows two representatives of the same coset
in `V ⧸ U` to be mapped by `T` to distinct cosets, showing that `T`-invariance is necessary
for well-definedness of the quotient operator `T/U`.
-/
lemma quotient_operator_sensitivity_counterexample :
    ∃ (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      (U : Submodule ℝ (ℝ × ℝ))
      (v₁ v₂ : ℝ × ℝ),
      ¬ (∀ u ∈ U, T u ∈ U) ∧
      U.mkQ v₁ = U.mkQ v₂ ∧
      U.mkQ (T v₁) ≠ U.mkQ (T v₂) := by
  let T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun p => (0, p.1)
      map_add' := fun p q => by
        ext <;> dsimp; ring
      map_smul' := fun c p => by
        ext <;> dsimp; ring }
  let U : Submodule ℝ (ℝ × ℝ) := Submodule.span ℝ {((1, 0) : ℝ × ℝ)}
  refine ⟨T, U, (1, 0), (0, 0), ?_, ?_, ?_⟩
  · intro hU
    have h_in : ((1, 0) : ℝ × ℝ) ∈ U := Submodule.subset_span (Set.mem_singleton _)
    have h_out : T (1, 0) ∈ U := hU (1, 0) h_in
    rw [Submodule.mem_span_singleton] at h_out
    rcases h_out with ⟨c, hc⟩
    have h2 : (0 : ℝ) = 1 := by
      have := congrArg Prod.snd hc
      dsimp [T] at this
      linarith
    norm_num at h2
  · refine (Submodule.Quotient.eq U).mpr ?_
    have h_mem : ((1, 0) : ℝ × ℝ) ∈ U := Submodule.subset_span (Set.mem_singleton _)
    simpa using h_mem
  · intro h_eq
    have h_mem : T (1, 0) - T (0, 0) ∈ U := (Submodule.Quotient.eq U).mp h_eq
    rw [Submodule.mem_span_singleton] at h_mem
    rcases h_mem with ⟨c, hc⟩
    have h2 : (0 : ℝ) = 1 := by
      have := congrArg Prod.snd hc
      dsimp [T] at this
      linarith
    norm_num at h2

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (U : Submodule 𝔽 V)
    (v₁ v₂ : V) : True := by
  have _ := (T, U, v₁, v₂)
  fail_if_success
    (have _ : ¬ (U.mkQ v₁ = U.mkQ v₂ → U.mkQ (T v₁) = U.mkQ (T v₂)) := by aesop)
  fail_if_success
    (have _ : ¬ (U.mkQ v₁ = U.mkQ v₂ → U.mkQ (T v₁) = U.mkQ (T v₂)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks.quotient_operator_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_operator_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter1.Checks
