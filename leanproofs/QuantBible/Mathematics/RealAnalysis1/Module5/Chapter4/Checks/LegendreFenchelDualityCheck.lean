import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.LegendreFenchelDuality

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.LegendreFenchelDuality
# Markdown Proof: [[Proof of the Legendre-Fenchel Duality and Conjugate Convexity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Shows that removing convexity from Part 3 allows a continuous function `f(x) = -x^2`
-- on `I = [-1, 1]` whose biconjugate at `x₀ = 0` strictly exceeds `f(0)` (in fact
-- `(f^*)^*(0) = 1 ≠ 0 = f(0)`).
/--
Demonstrates that removing convexity from Fenchel-Moreau biconjugation breaks
`(f^*)^*(x₀) = f(x₀)`: for `f(x) = -x^2` on `I = [-1, 1]`, `f` is continuous on the
convex set `I`, yet `f^*(t) = |t| + 1` and `(f^*)^*(0) = -1 < 0 = f(0)`.
-/
lemma legendre_biconjugate_sensitivity_counterexample :
    ∃ (I : Set ℝ) (f : ℝ → ℝ),
      Convex ℝ I ∧
      ContinuousOn f I ∧
      ∃ x₀ ∈ I, legendreBiconjugate I f x₀ ≠ f x₀ := by
  let I : Set ℝ := Set.Icc (-1) 1
  let f : ℝ → ℝ := fun x => -(x ^ 2)
  have hI_conv : Convex ℝ I := convex_Icc (-1) 1
  have hcont : ContinuousOn f I := (continuous_pow 2).neg.continuousOn
  refine ⟨I, f, hI_conv, hcont, 0, ⟨by norm_num, by norm_num⟩, ?_⟩
  have hconj_ge : ∀ t : ℝ, 1 ≤ legendreConjugate I f t := by
    intro t
    have hbdd : t ∈ dualDomain I f := by
      refine ⟨|t| + 1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have h1 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
      have h2 : t * x ≤ |t| := by
        calc t * x ≤ |t * x| := le_abs_self _
          _ = |t| * |x| := abs_mul t x
          _ ≤ |t| * 1 := by
              gcongr
              exact abs_le.mpr hx
          _ = |t| := mul_one _
      dsimp only [f]
      linarith
    have h_1 : t * 1 - f 1 ≤ legendreConjugate I f t :=
      le_csSup hbdd ⟨1, ⟨by norm_num, by norm_num⟩, rfl⟩
    have h_m1 : t * (-1) - f (-1) ≤ legendreConjugate I f t :=
      le_csSup hbdd ⟨-1, ⟨by norm_num, by norm_num⟩, rfl⟩
    dsimp only [f] at h_1 h_m1
    have : 0 ≤ t ∨ t ≤ 0 := le_total 0 t
    rcases this with ht | ht <;> linarith
  have h0_dom : (0 : ℝ) ∈ dualDomain I f := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [f]
    nlinarith [hx.1, hx.2]
  have hbi_le : legendreBiconjugate I f 0 ≤ -1 := by
    refine csSup_le ⟨0 * 0 - legendreConjugate I f 0, 0, h0_dom, rfl⟩ ?_
    rintro _ ⟨t, _, rfl⟩
    linarith [hconj_ge t]
  dsimp only [f]
  linarith

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (I : Set ℝ)
    (f : ℝ → ℝ)
    (hI_conv : Convex ℝ I)
    (hconv : ConvexOn ℝ I f)
    (hcont : ContinuousOn f I)
    (x₀ : ℝ)
    (hx₀ : x₀ ∈ I) : True := by
  have _ : Convex ℝ I ∧ ConvexOn ℝ I f ∧ ContinuousOn f I ∧ x₀ ∈ I :=
    ⟨hI_conv, hconv, hcont, hx₀⟩
  fail_if_success
    (have _ : legendreBiconjugate I f x₀ ≠ f x₀ := by aesop)
  fail_if_success
    (have _ : legendreBiconjugate I f x₀ ≠ f x₀ := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.legendre_biconjugate_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms legendre_biconjugate_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
