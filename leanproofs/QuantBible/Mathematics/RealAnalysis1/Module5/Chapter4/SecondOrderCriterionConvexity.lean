-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.DifferentialCriteriaMonotonicity

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Curve Sketching and Differential Analysis
# Target: Second-Order Differential Criterion for Convexity (Propositions 1–2)
# Markdown Proof: [[Proof of Second-Order Differential Criterion for Convexity]]
# Signature Fidelity Note: An open interval $(a, b) \subset \mathbb{R}$ with
  $-\infty \le a < b \le +\infty$ is represented by `s : Set ℝ` with `hs_open : IsOpen s`
  and `hs_conv : Convex ℝ s`. Twice differentiability on `s` is represented by
  `hf : DifferentiableOn ℝ f s` and `hf' : DifferentiableOn ℝ (deriv f) s`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Proposition 1 (Second-Order Criterion for Convexity):
If `s ⊆ ℝ` is an open convex set (an open interval `(a, b)` with `-∞ ≤ a < b ≤ +∞`)
and `f : ℝ → ℝ` is twice differentiable on `s`, then `f` is convex on `s`
if and only if `f''(x) ≥ 0` for all `x ∈ s`.
-/
theorem second_order_criterion_convex
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hf' : DifferentiableOn ℝ (deriv f) s) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, 0 ≤ deriv (deriv f) x := by
  have h1 : ConvexOn ℝ s f ↔ MonotoneOn (deriv f) s := by
    constructor
    · intro hconv
      exact hconv.monotoneOn_deriv (fun x hx => (hf x hx).differentiableAt (hs_open.mem_nhds hx))
    · intro hmono
      exact MonotoneOn.convexOn_of_deriv hs_conv hf.continuousOn (hf.mono interior_subset)
        (hmono.mono interior_subset)
  have h2 : MonotoneOn (deriv f) s ↔ ∀ x ∈ s, 0 ≤ deriv (deriv f) x :=
    differential_criteria_nondecreasing s (deriv f) hs_open hs_conv hf'
  exact h1.trans h2

/--
Proposition 2 (Second-Order Criterion for Strict Convexity):
If `s ⊆ ℝ` is an open convex set and `f : ℝ → ℝ` is twice differentiable on `s`
with `f''(x) > 0` for all `x ∈ s`, then `f` is strictly convex on `s`.
-/
theorem second_order_criterion_strictly_convex
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hf' : DifferentiableOn ℝ (deriv f) s)
    (hderiv2 : ∀ x ∈ s, 0 < deriv (deriv f) x) :
    StrictConvexOn ℝ s f := by
  have hmono : StrictMonoOn (deriv f) s :=
    differential_criteria_strictly_increasing s (deriv f) hs_open hs_conv hf' hderiv2
  have hmono : StrictMonoOn (deriv f) s :=
    differential_criteria_strictly_increasing s (deriv f) hs_open hs_conv hf' hderiv2
  have _ := hmono
  exact strictConvexOn_of_deriv2_pos hs_conv hf.continuousOn
    (fun x hx => hderiv2 x (interior_subset hx))

-- Zone 6: Non-Vacuity Witness
/--
Non-vacuity witness: `f(x) = x ^ 2` on `s = Set.univ` satisfies all hypotheses of
`second_order_criterion_convex` and `second_order_criterion_strictly_convex`.
-/
theorem second_order_criterion_convex_witness :
    ConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x ^ 2) ∧
    StrictConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => x ^ 2) := by
  let f : ℝ → ℝ := fun x => x ^ 2
  have hs_open : IsOpen (Set.univ : Set ℝ) := isOpen_univ
  have hs_conv : Convex ℝ (Set.univ : Set ℝ) := convex_univ
  have hf : DifferentiableOn ℝ f Set.univ := (differentiable_pow 2).differentiableOn
  have hderiv_eq : deriv f = fun x : ℝ => 2 * x := by
    ext x
    simp [f]
  have hf' : DifferentiableOn ℝ (deriv f) Set.univ := by
    rw [hderiv_eq]
    exact (differentiable_const (2 : ℝ) |>.mul differentiable_id).differentiableOn
  have hderiv2 : ∀ x ∈ (Set.univ : Set ℝ), 0 < deriv (deriv f) x := by
    intro x _
    rw [hderiv_eq]
    norm_num
  exact ⟨(second_order_criterion_convex Set.univ f hs_open hs_conv hf hf').mpr
      (fun x hx => le_of_lt (hderiv2 x hx)),
    second_order_criterion_strictly_convex Set.univ f hs_open hs_conv hf hf' hderiv2⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.second_order_criterion_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_order_criterion_convex

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.second_order_criterion_strictly_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_order_criterion_strictly_convex

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.second_order_criterion_convex_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms second_order_criterion_convex_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
