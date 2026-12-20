-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.ClusterPt
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.CaratheodoryDifferentiabilityCriterion

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 2 - Rules of Differentiation
# Target: Theorem: The Carathéodory Differentiability Criterion
# Markdown Proof: [[Proof of The Carathéodory Differentiability Criterion]]
# Primary Source: Constantin Carathéodory, *Theory of Functions of a Complex Variable*, 1954;
  see also Stephen Abbott, *Understanding Analysis*, 2nd ed., 2015, Exercise 5.2.9
  (ISBN 978-1-4939-2711-1).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The function `f : E → ℝ` and auxiliary function `ψ : E → ℝ` are represented as total functions
  `ℝ → ℝ` restricted to the domain set `E : Set ℝ`, using `DifferentiableWithinAt`,
  `ContinuousWithinAt`, and `derivWithin`. The accumulation-point condition `x₀ ∈ E'` is
  expressed as `AccPt x₀ (𝓟 E)`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; reuses `Module5.Chapter1.caratheodory_differentiability_criterion`.)

-- Zone 4: Private Algebraic Helper Lemmas
-- (None required; proof delegates directly to `Module5.Chapter1`.)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**The Carathéodory Differentiability Criterion.**
Let `E ⊆ ℝ`, `f : ℝ → ℝ`, and `x₀ ∈ E ∩ E'`. Then `f` is differentiable within `E` at `x₀`
if and only if there exists `ψ : ℝ → ℝ` continuous within `E` at `x₀` such that
`f x - f x₀ = ψ x * (x - x₀)` for all `x ∈ E`. Moreover, for any such `ψ`,
`ψ x₀ = derivWithin f E x₀`.
-/
theorem caratheodory_criterion
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E)) :
    (DifferentiableWithinAt ℝ f E x₀ ↔
      ∃ ψ : ℝ → ℝ,
        ContinuousWithinAt ψ E x₀ ∧
        (∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀))) ∧
    (∀ ψ : ℝ → ℝ,
      ContinuousWithinAt ψ E x₀ →
      (∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀)) →
      ψ x₀ = derivWithin f E x₀) :=
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.caratheodory_differentiability_criterion
    E f x₀ h_mem h_acc

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `caratheodory_criterion` are jointly satisfiable
by the non-constant quadratic function `f(x) = x^2` on `E = Set.univ` at `x₀ = 1`, where
`ψ(x) = x + 1` is non-constant and continuous at `1`.
-/
lemma caratheodory_criterion_witness :
    ∃ (E : Set ℝ) (f ψ : ℝ → ℝ) (x₀ : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      ContinuousWithinAt ψ E x₀ ∧
      (∀ x ∈ E, f x - f x₀ = ψ x * (x - x₀)) ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) :=
  QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.caratheodory_differentiability_criterion_witness

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.caratheodory_criterion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caratheodory_criterion

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.caratheodory_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caratheodory_criterion_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
