import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.TheLinearMapLemma

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.TheLinearMapLemma
# Markdown Proof: [[Proof of the Linear Map Lemma]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the basis assumption and replaces it with an arbitrary linearly dependent
-- tuple `v : Fin 2 → ℝ`. Exhibits target values `w = ![1, 2]` such that no linear map
-- `T : ℝ →ₗ[ℝ] ℝ` satisfies `T (v k) = w k` for every `k : Fin 2`.
/--
Demonstrates that removing the basis requirement permits a linearly dependent
family of vectors `v` and target values `w` for which no linear map `T`
satisfies `T (v k) = w k` for all `k`.
-/
lemma the_linear_map_lemma_sensitivity_counterexample :
    ∃ (v : Fin 2 → ℝ) (w : Fin 2 → ℝ),
      ¬ ∃ T : ℝ →ₗ[ℝ] ℝ, ∀ k : Fin 2, T (v k) = w k := by
  refine ⟨fun _ => (1 : ℝ), ![1, 2], ?_⟩
  rintro ⟨T, hT⟩
  have h0 : T 1 = 1 := hT 0
  have h1 : T 1 = 2 := hT 1
  have h_eq : (1 : ℝ) = 2 := by rw [← h0, h1]
  norm_num at h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    {𝕜 : Type*} [Field 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    {W : Type*} [AddCommGroup W] [Module 𝕜 W]
    (n : ℕ)
    (b : Module.Basis (Fin n) 𝕜 V)
    (w : Fin n → W) : True := by
  have _ := (n, b, w)
  fail_if_success
    (have _ : ¬ (∃! T : V →ₗ[𝕜] W, ∀ k : Fin n, T (b k) = w k) := by aesop)
  fail_if_success
    (have _ : ¬ (∃! T : V →ₗ[𝕜] W, ∀ k : Fin n, T (b k) = w k) := by simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks.the_linear_map_lemma_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms the_linear_map_lemma_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.Checks
