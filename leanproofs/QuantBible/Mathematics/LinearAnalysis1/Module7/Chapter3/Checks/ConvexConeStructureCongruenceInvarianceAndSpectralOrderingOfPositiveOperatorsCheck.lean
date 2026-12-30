import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.ConvexConeStructureCongruenceInvarianceAndSpectralOrderingOfPositiveOperators

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.ConvexConeStructureCongruenceInvarianceAndSpectralOrderingOfPositiveOperators
# Markdown Proof: [[Proof of Convex Cone Structure, Congruence Invariance, and Spectral Ordering of
  Positive Operators.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the nonnegativity hypothesis `0 ≤ c` in
`positive_smul_nonneg` allows a positive operator `T = I` on `ℝ²` to be mapped
to `-I`, which fails positivity.
-/
lemma positive_smul_nonneg_sensitivity_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) (c : ℝ),
      T.IsSymmetric ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re (inner ℝ (T v) v)) ∧
      ¬ (∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re (inner ℝ (((c : ℝ) • T) v) v)) := by
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.id
  refine ⟨T, -1, ?_, ?_, ?_⟩
  · intro x y
    simp [T]
  · intro v
    simp only [T, LinearMap.id_apply, RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct,
      Fin.sum_univ_two, dotProduct, star_trivial]
    nlinarith [mul_self_nonneg (v.ofLp 0), mul_self_nonneg (v.ofLp 1)]
  · push Not
    refine ⟨WithLp.toLp 2 ![1, 0], ?_⟩
    simp [T]

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (c : ℝ)
    (h_c : 0 ≤ c)
    (h_symm : T.IsSymmetric)
    (h_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v)) : True := by
  have _ := And.intro h_c (And.intro h_symm h_pos)
  fail_if_success
    (have _ : ¬ (∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (((c : 𝕜) • T) v) v)) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (((c : 𝕜) • T) v) v)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.positive_smul_nonneg_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms positive_smul_nonneg_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
