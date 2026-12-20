-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.ModulatedSineFunctions

/-!
# Volume: Mathematics / Real Analysis 1 / Module 5 - Differentiation
# Chapter: Chapter 2 - The Algebra of Derivatives
# Target: Proposition: Differentiability Without Derivative Continuity
# Markdown Proof: [[Proof of Differentiability Without Derivative Continuity]]
# Primary Source: Abbott, *Understanding Analysis*, 2nd ed., 2015, Section 5.2 (ISBN: 978-1-4939-2711-1)
# Signature Fidelity Note: Every premise matches the Markdown statement 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

open Filter Topology
open QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
/--
Re-exports the canonical counterexample function $f(x) = x^2 \sin(1/x)$ for $x \neq 0$ and
$f(0) = 0$ from `Module5.Chapter1.ModulatedSineFunctions`.
-/
noncomputable abbrev diffWithoutDerivContFn (x : ℝ) : ℝ :=
  modulatedSine2 x

/--
Verifies that `diffWithoutDerivContFn` agrees with `modulatedSine2` everywhere.
-/
lemma diffWithoutDerivContFn_eq_modulatedSine2 (x : ℝ) :
    diffWithoutDerivContFn x = modulatedSine2 x := rfl

-- Zone 4: Private Algebraic Helper Lemmas
-- Reuses `modulatedSine2_differentiable_and_deriv_discontinuous_at_zero` from Chapter 1.

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that there exists a function $f : \mathbb{R} \to \mathbb{R}$ (explicitly,
$f(x) = x^2 \sin(1/x)$ for $x \neq 0$ and $f(0) = 0$) that is differentiable everywhere on
$\mathbb{R}$ with $f'(0) = 0$, yet whose derivative $f'$ is discontinuous at $x = 0$.
-/
theorem differentiability_without_derivative_continuity :
    Differentiable ℝ diffWithoutDerivContFn ∧
    deriv diffWithoutDerivContFn 0 = 0 ∧
    ¬ ContinuousAt (deriv diffWithoutDerivContFn) 0 := by
  exact modulatedSine2_differentiable_and_deriv_discontinuous_at_zero

/--
Existential corollary: there exists $f : \mathbb{R} \to \mathbb{R}$ differentiable everywhere
on $\mathbb{R}$ whose derivative is not continuous at $0$.
-/
theorem exists_differentiable_with_discontinuous_deriv :
    ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ ¬ ContinuousAt (deriv f) 0 := by
  refine ⟨diffWithoutDerivContFn, ?_, ?_⟩
  · exact differentiability_without_derivative_continuity.1
  · exact differentiability_without_derivative_continuity.2.2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
-- Exemption Note: `differentiability_without_derivative_continuity` and
-- `exists_differentiable_with_discontinuous_deriv` are unconditional propositions over
-- canonical `ℝ` with zero `Prop` premises (Exemption 2 in Lean 4 General Conventions).
-- We certify non-degeneracy of the witness function below.
/--
Certifies that `diffWithoutDerivContFn` is non-constant on `ℝ`.
-/
lemma diffWithoutDerivContFn_witness :
    ∃ x₁ x₂ : ℝ, diffWithoutDerivContFn x₁ ≠ diffWithoutDerivContFn x₂ := by
  exact modulatedSineFunctions_witness.2

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.diffWithoutDerivContFn_eq_modulatedSine2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffWithoutDerivContFn_eq_modulatedSine2

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.differentiability_without_derivative_continuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiability_without_derivative_continuity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.exists_differentiable_with_discontinuous_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_differentiable_with_discontinuous_deriv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.diffWithoutDerivContFn_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diffWithoutDerivContFn_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
