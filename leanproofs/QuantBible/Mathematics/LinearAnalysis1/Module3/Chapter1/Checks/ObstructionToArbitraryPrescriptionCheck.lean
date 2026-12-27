import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.ObstructionToArbitraryPrescription

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module3.Chapter1.ObstructionToArbitraryPrescription
# Markdown Proof: [[Proof of Obstruction to Arbitrary Prescription on Linearly Dependent Lists]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1.Checks

open QuantBible.LinearAnalysis1.Module3.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the linear-dependence premise `h_dep` and exhibits the linearly independent
-- list `v = ![1]` in `ℝ` with `W = ℝ`, for which every target `w : Fin 1 → ℝ`
-- is realized by a linear map `T : ℝ →ₗ[ℝ] ℝ`.
/--
Demonstrates that removing the linear-dependence premise admits a concrete
model over `ℝ` in which every target prescription is achievable by a linear map.
-/
lemma obstruction_to_arbitrary_prescription_sensitivity_counterexample :
    ∃ (m : ℕ) (v : Fin m → ℝ),
      (∃ w : ℝ, w ≠ 0) ∧
      ¬ (∃ w : Fin m → ℝ, ¬ ∃ T : ℝ →ₗ[ℝ] ℝ, ∀ k : Fin m, T (v k) = w k) := by
  refine ⟨1, fun _ => (1 : ℝ), ⟨1, one_ne_zero⟩, ?_⟩
  push Not
  intro w
  refine ⟨LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (w 0), ?_⟩
  intro k
  have hk : k = 0 := Subsingleton.elim k 0
  rw [hk]
  simp

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W]
    (m : ℕ)
    (v : Fin m → V)
    (h_W : ∃ w : W, w ≠ 0)
    (h_dep : ¬ LinearIndependent 𝔽 v) : True := by
  have _ := And.intro h_W h_dep
  fail_if_success
    (have _ : ¬ (∃ w : Fin m → W, ¬ ∃ T : V →ₗ[𝔽] W, ∀ k : Fin m, T (v k) = w k) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∃ w : Fin m → W, ¬ ∃ T : V →ₗ[𝔽] W, ∀ k : Fin m, T (v k) = w k) := by
      simp)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.Checks.obstruction_to_arbitrary_prescription_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obstruction_to_arbitrary_prescription_sensitivity_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter1.Checks
