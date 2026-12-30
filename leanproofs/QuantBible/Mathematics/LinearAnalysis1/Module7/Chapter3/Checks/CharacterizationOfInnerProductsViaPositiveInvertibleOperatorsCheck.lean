import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.CharacterizationOfInnerProductsViaPositiveInvertibleOperators

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.CharacterizationOfInnerProductsViaPositiveInvertibleOperators
# Markdown Proof: [[Proof of Characterization of Inner Products via Positive Invertible Operators.md]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the bijectivity (invertibility) hypothesis on `T` and exhibits the zero operator
-- on `EuclideanSpace ℝ (Fin 2)`, which is symmetric and positive semidefinite, yet
-- `twistedForm 0` fails definiteness and is therefore not an inner product.
/--
Demonstrates that removing invertibility (`Function.Bijective T`) from
`characterization_part_a_reverse` admits a concrete symmetric, positive semidefinite
operator whose twisted form is not an inner product.
-/
lemma characterization_drop_invertibility_counterexample :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      (∀ v : EuclideanSpace ℝ (Fin 2), 0 ≤ RCLike.re (inner ℝ (T v) v)) ∧
      ¬ (∃ c : InnerProductSpace.Core ℝ (EuclideanSpace ℝ (Fin 2)),
          ∀ u v, c.inner u v = twistedForm T u v) := by
  refine ⟨0, ?_, ?_, ?_⟩
  · intro u v
    simp
  · intro v
    simp
  · rintro ⟨c, hc⟩
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have hx_ne : x ≠ 0 := by
      intro h
      have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) h
      simp [x, EuclideanSpace.single] at h0
    have h_zero : c.inner x x = 0 := by
      rw [hc x x, twistedForm]
      simp
    exact hx_ne (c.definite x h_zero)

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_symm : T.IsSymmetric)
    (h_pos : ∀ v : V, 0 ≤ RCLike.re (inner 𝕜 (T v) v))
    (h_bij : Function.Bijective T) : True := by
  have _ := And.intro h_symm (And.intro h_pos h_bij)
  fail_if_success
    (have _ : ¬ (∃ c : InnerProductSpace.Core 𝕜 V, ∀ u v, c.inner u v = twistedForm T u v) := by
      aesop)
  fail_if_success
    (have _ : ¬ (∃ c : InnerProductSpace.Core 𝕜 V, ∀ u v, c.inner u v = twistedForm T u v) := by
      linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks.characterization_drop_invertibility_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms characterization_drop_invertibility_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter3.Checks
