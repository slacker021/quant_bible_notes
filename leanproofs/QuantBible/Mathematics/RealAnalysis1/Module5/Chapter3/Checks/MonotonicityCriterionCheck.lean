import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.MonotonicityCriterion

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.MonotonicityCriterion
# Markdown Proof: [[Proof of the Monotonicity Criterion for Differentiable Functions]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the convexity (connectedness) premise `hs : Convex ℝ s` and exhibits
-- `s = {0, 2}` (or two disjoint intervals `Ioo 0 1 ∪ Ioo 2 3`) with a locally constant
-- function that has `derivWithin f s x = 0` everywhere on `s` yet is NOT non-decreasing.
/--
Demonstrates that removing the convexity premise `hs : Convex ℝ s` admits a
differentiable function `f` on `s = Ioo 0 1 ∪ Ioo 2 3` with `derivWithin f s x ≥ 0`
for all `x ∈ s`, yet `f` fails to be non-decreasing on `s`.
-/
lemma monotonicity_criterion_sensitivity_counterexample :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      DifferentiableOn ℝ f s ∧
      (∀ x ∈ s, 0 ≤ derivWithin f s x) ∧
      ¬ MonotoneOn f s := by
  let s : Set ℝ := Set.Ioo 0 1 ∪ Set.Ioo 2 3
  let f : ℝ → ℝ := fun x => if x < 1.5 then 1 else 0
  have hdiff : DifferentiableOn ℝ f s := by
    intro x hx
    rcases hx with hx | hx
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds hx
      have heq : f =ᶠ[nhds x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem hmem (fun y hy => by
          dsimp only [f]
          exact ite_eq_left (by linarith [hy.2]))
      exact (differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq heq |>.differentiableWithinAt
    · have hmem : Set.Ioo (2 : ℝ) 3 ∈ nhds x := isOpen_Ioo.mem_nhds hx
      have heq : f =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem hmem (fun y hy => by
          dsimp only [f]
          exact ite_eq_right (by linarith [hy.1]))
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq heq |>.differentiableWithinAt
  have hderiv : ∀ x ∈ s, 0 ≤ derivWithin f s x := by
    intro x hx
    have hopen : IsOpen s := isOpen_Ioo.union isOpen_Ioo
    rw [derivWithin_of_isOpen hopen hx]
    rcases hx with hx | hx
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds x := isOpen_Ioo.mem_nhds hx
      have heq : f =ᶠ[nhds x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem hmem (fun y hy => by
          dsimp only [f]
          exact ite_eq_left (by linarith [hy.2]))
      rw [heq.deriv_eq, deriv_const]
    · have hmem : Set.Ioo (2 : ℝ) 3 ∈ nhds x := isOpen_Ioo.mem_nhds hx
      have heq : f =ᶠ[nhds x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem hmem (fun y hy => by
          dsimp only [f]
          exact ite_eq_right (by linarith [hy.1]))
      rw [heq.deriv_eq, deriv_const]
  refine ⟨s, f, hdiff, hderiv, ?_⟩
  intro hmono
  have h1 : (0.5 : ℝ) ∈ s := Or.inl (by norm_num)
  have h2 : (2.5 : ℝ) ∈ s := Or.inr (by norm_num)
  have hle : f 0.5 ≤ f 2.5 := hmono h1 h2 (by norm_num)
  dsimp only [f] at hle
  norm_num at hle

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hderiv : ∀ x ∈ s, 0 < derivWithin f s x) : True := by
  have _ : Convex ℝ s ∧ DifferentiableOn ℝ f s ∧ (∀ x ∈ s, 0 < derivWithin f s x) :=
    ⟨hs, hf, hderiv⟩
  fail_if_success
    (have _ : ¬ StrictMonoOn f s := by aesop)
  fail_if_success
    (have _ : ¬ StrictMonoOn f s := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks.monotonicity_criterion_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_criterion_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.Checks
