import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.RankInjectivitySurjectivitySingularValues

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.
  RankInjectivitySurjectivitySingularValues
# Markdown Proof: [[Proof of Rank, Injectivity, and Surjectivity via Positive Singular Values]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the eigenbasis condition `h_eig` and exhibits the zero map on ℝ² with
-- purported eigenvalues `μ = 1` where the rank conclusion fails.
/--
Demonstrates that removing the eigenbasis relation `h_eig` allows a concrete model
on `EuclideanSpace ℝ (Fin 2)` for which the number of positive `Real.sqrt (μ i)` does
not equal `Module.finrank ℝ (LinearMap.range T)`.
-/
lemma rank_injectivity_surjectivity_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (μ : Fin 2 → ℝ),
      (∀ i : Fin 2, 0 ≤ μ i) ∧
      Module.finrank ℝ (LinearMap.range T) ≠
        (Finset.univ.filter (fun i : Fin 2 => 0 < Real.sqrt (μ i))).card := by
  refine ⟨0, EuclideanSpace.basisFun (Fin 2) ℝ, fun _ => 1, ?_, ?_⟩
  · intro _
    norm_num
  · intro h_eq
    have h_card : (Finset.univ.filter (fun i : Fin 2 => 0 < Real.sqrt (1 : ℝ))).card = 2 := by
      simp
    rw [h_card, LinearMap.range_zero, finrank_bot] at h_eq
    norm_num at h_eq

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    {n : ℕ}
    (T : V →ₗ[𝕜] W)
    (b : OrthonormalBasis (Fin n) 𝕜 V)
    (μ : Fin n → ℝ)
    (h_nonneg : ∀ i : Fin n, 0 ≤ μ i)
    (h_eig : ∀ i : Fin n, (T.adjoint ∘ₗ T) (b i) = (μ i : 𝕜) • b i) : True := by
  have _ := (T, b, μ)
  have _ : (∀ i : Fin n, 0 ≤ μ i) ∧
      (∀ i : Fin n, (T.adjoint ∘ₗ T) (b i) = (μ i : 𝕜) • b i) := ⟨h_nonneg, h_eig⟩
  fail_if_success
    (have _ : ¬ (Function.Injective T ↔ ∀ i : Fin n, Real.sqrt (μ i) ≠ 0) := by aesop)
  fail_if_success
    (have _ : ¬ (Function.Injective T ↔ ∀ i : Fin n, Real.sqrt (μ i) ≠ 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks.rank_injectivity_surjectivity_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_injectivity_surjectivity_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter5.Checks
