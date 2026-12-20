-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 3 - Mean Value Theorems
# Target: Theorem: Lagrange's Mean Value Theorem (Finite-Increment Theorem)
# Markdown Proof: [[Proof of Lagrange's Finite-Increment Theorem]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.10 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `f : ℝ → ℝ` is a real-valued function on `ℝ`, `a b : ℝ` with `hab : a < b` define
  the closed interval `[a, b]`, `hcont : ContinuousOn f (Set.Icc a b)` asserts continuity
  on `[a, b]`, and `hdiff : DifferentiableOn ℝ f (Set.Ioo a b)` asserts differentiability
  on `(a, b)`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Proves Lagrange's Mean Value Theorem (Finite-Increment Theorem): if `f : ℝ → ℝ` is
continuous on `[a, b]` and differentiable on `(a, b)` with `a < b`, then there exists
`c ∈ (a, b)` such that `deriv f c = (f b - f a) / (b - a)`.
-/
theorem lagranges_mean_value_theorem
    (f : ℝ → ℝ)
    (a b : ℝ)
    (hab : a < b)
    (hcont : ContinuousOn f (Set.Icc a b))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, deriv f c = (f b - f a) / (b - a) :=
  exists_deriv_eq_slope f hab hcont hdiff

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `lagranges_mean_value_theorem` are jointly satisfiable
by the concrete non-affine function `f x = x ^ 2` on `[0, 2]`.
-/
lemma lagranges_mean_value_theorem_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      DifferentiableOn ℝ f (Set.Ioo a b) ∧
      f b ≠ f a := by
  refine ⟨fun x => x ^ 2, 0, 2, by norm_num, ?_, ?_, by norm_num⟩
  · exact (continuous_pow 2).continuousOn
  · exact (differentiable_pow 2).differentiableOn

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.lagranges_mean_value_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lagranges_mean_value_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.lagranges_mean_value_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lagranges_mean_value_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
