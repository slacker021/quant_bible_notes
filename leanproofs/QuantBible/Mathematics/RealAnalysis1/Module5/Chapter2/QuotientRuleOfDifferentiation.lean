-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - The Algebra of Derivatives
# Target: Theorem: The Quotient Rule of Differentiation
# Markdown Proof: [[Proof of The Quotient Rule of Differentiation]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.3(c) (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `f g : ℝ → ℝ` represent real-valued functions differentiable at `x₀ : ℝ`,
  `hf : HasDerivAt f f' x₀` and `hg : HasDerivAt g g' x₀` give their derivatives at `x₀`,
  and `hg_ne : g x₀ ≠ 0` ensures the denominator is nonzero at `x₀`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Proves the quotient rule of differentiation: if `f` and `g` are differentiable at `x₀`
with derivatives `f'` and `g'` respectively, and `g x₀ ≠ 0`, then `f / g` is differentiable
at `x₀` with derivative `(f' * g x₀ - f x₀ * g') / (g x₀) ^ 2`.
-/
theorem quotient_rule_of_differentiation
    (f g : ℝ → ℝ)
    (f' g' x₀ : ℝ)
    (hf : HasDerivAt f f' x₀)
    (hg : HasDerivAt g g' x₀)
    (hg_ne : g x₀ ≠ 0) :
    HasDerivAt (fun x => f x / g x) ((f' * g x₀ - f x₀ * g') / (g x₀) ^ 2) x₀ :=
  hf.div hg hg_ne

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `quotient_rule_of_differentiation` are jointly
satisfiable by concrete non-constant functions `f x = x` and `g x = x + 1` at `x₀ = 1`.
-/
lemma quotient_rule_of_differentiation_witness :
    ∃ (f g : ℝ → ℝ) (f' g' x₀ : ℝ),
      HasDerivAt f f' x₀ ∧
      HasDerivAt g g' x₀ ∧
      g x₀ ≠ 0 ∧
      f' ≠ 0 ∧
      g' ≠ 0 := by
  refine ⟨fun x => x, fun x => x + 1, 1, 1, 1, ?_, ?_, by norm_num, by norm_num, by norm_num⟩
  · exact hasDerivAt_id 1
  · exact (hasDerivAt_id (1 : ℝ)).add_const 1

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.quotient_rule_of_differentiation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_rule_of_differentiation

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.quotient_rule_of_differentiation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quotient_rule_of_differentiation_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
