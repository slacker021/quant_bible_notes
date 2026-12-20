import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.FirstOrderMonotonicityConvexity

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.FirstOrderMonotonicityConvexity
# Markdown Proof: [[Proof of First-Order Monotonicity Characterization of Convexity]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the convexity (interval connectedness) premise `hs_conv : Convex ℝ s`
-- and exhibits an open disconnected set `s = Ioo 0 1 ∪ Ioo 2 3` with a locally constant
-- function satisfying `MonotoneOn (deriv f) s` (since `deriv f = 0` everywhere on `s`),
-- yet failing to be convex on `s` because `s` itself is not convex.
/--
Demonstrates that removing the convexity premise `hs_conv : Convex ℝ s` admits a
differentiable function `f` on the open set `s = Ioo 0 1 ∪ Ioo 2 3` with `deriv f`
non-decreasing on `s`, yet `f` fails to be convex on `s`.
-/
lemma first_order_convexity_sensitivity_counterexample :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      IsOpen s ∧
      DifferentiableOn ℝ f s ∧
      MonotoneOn (deriv f) s ∧
      ¬ ConvexOn ℝ s f := by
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
  have hmono : MonotoneOn (deriv f) s := by
    intro x hx y hy _
    rw [hderiv x hx, hderiv y hy]
  refine ⟨s, f, hopen, hdiff, hmono, ?_⟩
  intro hconv
  have h1 : (0.5 : ℝ) ∈ s := Or.inl (by norm_num)
  have h2 : (2.5 : ℝ) ∈ s := Or.inr (by norm_num)
  have hmid : (1 / 2 : ℝ) • (0.5 : ℝ) + (1 / 2 : ℝ) • (2.5 : ℝ) ∈ s :=
    hconv.1 h1 h2 (by norm_num) (by norm_num) (by norm_num)
  have hmid_val : (1 / 2 : ℝ) • (0.5 : ℝ) + (1 / 2 : ℝ) • (2.5 : ℝ) = (1.5 : ℝ) := by
    simp only [smul_eq_mul]; norm_num
  rw [hmid_val] at hmid
  rcases hmid with ⟨_, hlt⟩ | ⟨hgt, _⟩
  · norm_num at hlt
  · norm_num at hgt

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) : True := by
  have _ : IsOpen s ∧ Convex ℝ s ∧ DifferentiableOn ℝ f s :=
    ⟨hs_open, hs_conv, hf⟩
  fail_if_success
    exact (by exact first_order_convex_iff_monotone_deriv s f hs_open hs_conv hf : True)
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.Checks
