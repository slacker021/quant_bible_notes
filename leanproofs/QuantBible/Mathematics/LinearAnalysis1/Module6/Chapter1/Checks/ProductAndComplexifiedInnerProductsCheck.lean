import QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter1.ProductAndComplexifiedInnerProducts

/-!
# Audit File for: QuantBible.LinearAnalysis1.Module6.Chapter1.ProductAndComplexifiedInnerProducts
# Markdown Proof: [[Proof of Product and Complexified Inner Products]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module6.Chapter1.Checks

open QuantBible.LinearAnalysis1.Module6.Chapter1

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the definiteness hypothesis (`h_def`) for a factor inner product on `ℝ`:
-- the zero bilinear form satisfies positivity, additivity, homogeneity, and symmetry,
-- yet `productInner` fails definiteness.
/--
Demonstrates that removing definiteness of the factor inner products admits a
concrete model on `Fin 2 → ℝ` where `productInner` vanishes on a nonzero vector.
-/
lemma product_inner_definiteness_counterexample :
    let ip : Fin 2 → ℝ → ℝ → ℝ := fun _ _ _ => 0
    (∀ k (x : ℝ), 0 ≤ RCLike.re (ip k x x)) ∧
    (∀ k (x : ℝ), RCLike.im (ip k x x) = 0) ∧
    (∀ k (x y z : ℝ), ip k (x + y) z = ip k x z + ip k y z) ∧
    (∀ k (c x y : ℝ), ip k (c • x) y = c * ip k x y) ∧
    (∀ k (x y : ℝ), ip k x y = starRingEnd ℝ (ip k y x)) ∧
    ¬ (∀ v : Fin 2 → ℝ, productInner ip v v = 0 ↔ v = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _
    simp
  · intro _ _
    simp
  · intro _ _ _ _
    simp
  · intro _ _ _ _
    simp
  · intro _ _ _
    simp
  · intro h_def
    have h_zero : productInner (fun _ (_ _ : ℝ) => (0 : ℝ)) ![1, 0] ![1, 0] = 0 := by
      simp [productInner]
    have h_eq : (![1, 0] : Fin 2 → ℝ) = 0 := (h_def ![1, 0]).mp h_zero
    have h_contra : (1 : ℝ) = 0 := by
      simpa using congrFun h_eq 0
    norm_num at h_contra

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] : True := by
  fail_if_success
    (have _ : ¬ (∀ z : V × V, 0 ≤ (complexifiedInner z z).re) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ z : V × V, 0 ≤ (complexifiedInner z z).re) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.LinearAnalysis1.Module6.Chapter1.Checks.product_inner_definiteness_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_inner_definiteness_counterexample

end QuantBible.LinearAnalysis1.Module6.Chapter1.Checks
