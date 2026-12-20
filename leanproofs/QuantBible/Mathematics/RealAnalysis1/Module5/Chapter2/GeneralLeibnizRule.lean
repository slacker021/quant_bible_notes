-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Data.Nat.Choose.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Differentiation Rules and Algebra
# Target: Theorem: The General Leibniz Rule
# Markdown Proof: [[Proof of The General Leibniz Rule]]
# Primary Source: Standard real analysis (generalized Leibniz rule for higher-order derivatives
  of products via mathematical induction and Pascal's identity).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `E : Set ℝ` with `hE : IsOpen E` represents an open set $E \subseteq \mathbb{R}$,
  `n : ℕ` represents $n \in \mathbb{N}$, `u v : ℝ → ℝ` with `hu : ContDiffOn ℝ n u E`
  and `hv : ContDiffOn ℝ n v E` represent $n$-times continuously differentiable functions
  $u, v : E \to \mathbb{R}$, and `x : ℝ` with `hx : x ∈ E` represents $x \in E$.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Proves the General Leibniz Rule: if `E ⊆ ℝ` is open, `n : ℕ`, and `u, v : ℝ → ℝ`
are `C^n` on `E`, then for every `x ∈ E`, the `n`-th derivative of the pointwise
product `u * v` within `E` is given by the binomial sum
`∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * u^(k)(x) * v^(n-k)(x)`.
-/
theorem general_leibniz_rule
    (E : Set ℝ)
    (hE : IsOpen E)
    (n : ℕ)
    (u v : ℝ → ℝ)
    (hu : ContDiffOn ℝ n u E)
    (hv : ContDiffOn ℝ n v E)
    (x : ℝ)
    (hx : x ∈ E) :
    iteratedDerivWithin n (fun t => u t * v t) E x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * iteratedDerivWithin k u E x * iteratedDerivWithin (n - k) v E x := by
  -- Milestone 1: Establish uniqueness of differentiation on the open domain `E`.
  have hU : UniqueDiffOn ℝ E := hE.uniqueDiffOn
  -- Milestone 2: Extract local `ContDiffWithinAt` regularity for `u` and `v` at `x`.
  have hux : ContDiffWithinAt ℝ n u E x := hu.contDiffWithinAt hx
  have hvx : ContDiffWithinAt ℝ n v E x := hv.contDiffWithinAt hx
  -- Milestone 3: Apply Mathlib's generalized Leibniz formula for `iteratedDerivWithin`.
  simpa [mul_assoc, Pi.mul_def] using
    iteratedDerivWithin_mul (x := x) hx hU hux hvx

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `general_leibniz_rule` are jointly satisfiable
by non-constant `C^n` functions on a non-empty open domain for `n = 2`.
-/
lemma general_leibniz_rule_witness :
    ∃ (E : Set ℝ) (n : ℕ) (u v : ℝ → ℝ) (x : ℝ),
      IsOpen E ∧
      ContDiffOn ℝ n u E ∧
      ContDiffOn ℝ n v E ∧
      x ∈ E ∧
      n ≥ 1 ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, u x₁ ≠ u x₂) ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, v x₁ ≠ v x₂) := by
  refine ⟨Set.univ, 2, fun t => t, fun t => t ^ 2, 0, isOpen_univ, ?_, ?_,
    Set.mem_univ 0, by norm_num, ⟨0, Set.mem_univ 0⟩, ?_, ?_⟩
  · exact contDiffOn_id
  · exact contDiffOn_id.pow 2
  · exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩
  · exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.general_leibniz_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_leibniz_rule

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.general_leibniz_rule_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms general_leibniz_rule_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
