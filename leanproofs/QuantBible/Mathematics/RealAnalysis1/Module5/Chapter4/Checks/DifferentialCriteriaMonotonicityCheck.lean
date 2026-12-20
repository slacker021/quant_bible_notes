import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.DifferentialCriteriaMonotonicity

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.DifferentialCriteriaMonotonicity
# Markdown Proof: [[Proof of Differential Criteria for Interval Monotonicity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the convexity (interval connectedness) premise `hs_conv : Convex ℝ s`
-- and exhibits an open disconnected set `s = Ioo 0 1 ∪ Ioo 2 3` with a locally constant
-- function satisfying `deriv f x = 0` everywhere on `s` yet failing to be constant.
/--
Demonstrates that removing the convexity premise `hs_conv : Convex ℝ s` admits a
differentiable function `f` on the open set `s = Ioo 0 1 ∪ Ioo 2 3` with `deriv f x = 0`
for all `x ∈ s`, yet `f` fails to be constant on `s`.
-/
lemma differential_criteria_sensitivity_counterexample :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      IsOpen s ∧
      DifferentiableOn ℝ f s ∧
      (∀ x ∈ s, deriv f x = 0) ∧
      ¬ (∀ x ∈ s, ∀ y ∈ s, f x = f y) := by
  let s : Set ℝ := Set.Ioo 0 1 ∪ Set.Ioo 2 3
  let f : ℝ → ℝ := fun x => if x < 1.5 then 1 else 0
  have hopen : IsOpen s := isOpen_Ioo.union isOpen_Ioo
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
  have hderiv : ∀ x ∈ s, deriv f x = 0 := by
    intro x hx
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
  refine ⟨s, f, hopen, hdiff, hderiv, ?_⟩
  intro hconst
  have h1 : (0.5 : ℝ) ∈ s := Or.inl (by norm_num)
  have h2 : (2.5 : ℝ) ∈ s := Or.inr (by norm_num)
  have heq : f 0.5 = f 2.5 := hconst 0.5 h1 2.5 h2
  dsimp only [f] at heq
  norm_num at heq

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hderiv : ∀ x ∈ s, 0 < deriv f x) : True := by
  have _ : IsOpen s ∧ Convex ℝ s ∧ DifferentiableOn ℝ f s ∧ (∀ x ∈ s, 0 < deriv f x) :=
    ⟨hs_open, hs_conv, hf, hderiv⟩
  fail_if_success
    (have _ : ¬ StrictMonoOn f s := by aesop)
  fail_if_success
    (have _ : ¬ StrictMonoOn f s := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks.differential_criteria_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differential_criteria_sensitivity_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
