import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.EquivalentCharacterizationsOfIsometries

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.EquivalentCharacterizationsOfIsometries
# Markdown Proof: [[Proof of Equivalent Characterizations of Isometries]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that an arbitrary linear map between finite-dimensional inner product
spaces need not be an isometry: scaling by `2` on `EuclideanSpace ℝ (Fin 2)` violates
condition (a) (`∀ v, ‖S v‖ = ‖v‖`) and condition (b) (`S^* S = id`).
-/
lemma non_isometry_counterexample :
    ∃ (S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      ¬ (∀ v : EuclideanSpace ℝ (Fin 2), ‖S v‖ = ‖v‖) := by
  refine ⟨(2 : ℝ) • LinearMap.id, ?_⟩
  intro h
  have h0 := h (EuclideanSpace.single 0 1)
  simp [norm_smul] at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {n m : ℕ}
    (S : V →ₗ[𝕜] W)
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (f : OrthonormalBasis (Fin m) 𝕜 W) : True := by
  have _ := (S, e, f)
  fail_if_success
    (have _ : ¬ (∀ v : V, ‖S v‖ = ‖v‖) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ v : V, ‖S v‖ = ‖v‖) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks.non_isometry_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms non_isometry_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter4.Checks
