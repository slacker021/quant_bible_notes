-- Audit File: AsymptoticRigidityConvexCheck.lean
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.AsymptoticRigidityConvex

/-!
# Audit Check: Asymptotic Rigidity and Boundedness of Convex Functions
Verifies axiom purity (`#guard_msgs in #print axioms`), signature fidelity,
non-vacuity witnesses, and sensitivity counterexample smoke tests.
-/

open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 1: Axiom Purity Audit
/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.convex_bddAbove_is_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convex_bddAbove_is_const

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.convex_sublinear_is_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convex_sublinear_is_const

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.convex_on_Ioi_asymptotic_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms convex_on_Ioi_asymptotic_slope

-- Zone 2: Signature Fidelity & Smoke Tests
example : ∀ x y : ℝ, (fun _ : ℝ => (0 : ℝ)) x = (fun _ : ℝ => (0 : ℝ)) y :=
  witness_const_zero_part1

example :
    ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ ¬ ∀ x y : ℝ, f x = f y :=
  counterexample_unbounded_convex_not_const

-- Negative smoke test: boundedness cannot be omitted in Part 1
example : ¬ (∀ (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → ∀ x y : ℝ, f x = f y) := by
  intro h
  obtain ⟨f, hconv, hnc⟩ := counterexample_unbounded_convex_not_const
  exact hnc (h f hconv)

example : True := by
  fail_if_success
    have : ∀ (f : ℝ → ℝ), ConvexOn ℝ Set.univ f → ∀ x y : ℝ, f x = f y := by
      intro f hconv
      exact convex_bddAbove_is_const f hconv
  trivial
