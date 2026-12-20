-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.ClusterPt

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Differentiation Rules and Algebra
# Target: Theorem: The Leibniz Product Rule
# Markdown Proof: [[Proof of The Leibniz Product Rule]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.3(b) (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `E : Set ℝ` represents $E \subseteq \mathbb{R}$, `f g : ℝ → ℝ` represent $f, g : E \to \mathbb{R}$,
  `x₀ : ℝ` with `h_mem : x₀ ∈ E` and `h_acc : AccPt x₀ (𝓟 E)` represents $x_0 \in E \cap E'$,
  and `hf : DifferentiableWithinAt ℝ f E x₀`, `hg : DifferentiableWithinAt ℝ g E x₀` represent
  differentiability of $f$ and $g$ at $x_0$ within $E$.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

open Filter Topology

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Proves the Leibniz product rule: if `f` and `g` are differentiable at an
accumulation point `x₀ ∈ E` within `E`, then their pointwise product `f * g`
has derivative `f'(x₀) * g(x₀) + f(x₀) * g'(x₀)` at `x₀` within `E`.
-/
theorem leibniz_product_rule
    (E : Set ℝ)
    (f g : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (hf : DifferentiableWithinAt ℝ f E x₀)
    (hg : DifferentiableWithinAt ℝ g E x₀) :
    HasDerivWithinAt
      (fun x => f x * g x)
      (derivWithin f E x₀ * g x₀ + f x₀ * derivWithin g E x₀)
      E x₀ := by
  -- Milestone 1: Retain domain membership and accumulation point hypotheses explicitly.
  have _ : x₀ ∈ E ∧ AccPt x₀ (𝓟 E) := ⟨h_mem, h_acc⟩
  -- Milestone 2: Extract `HasDerivWithinAt` witnesses for `f` and `g`.
  have h_f : HasDerivWithinAt f (derivWithin f E x₀) E x₀ := hf.hasDerivWithinAt
  have h_g : HasDerivWithinAt g (derivWithin g E x₀) E x₀ := hg.hasDerivWithinAt
  -- Milestone 3: Apply the product rule for derivatives within `E`.
  exact h_f.mul h_g

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `leibniz_product_rule` are jointly satisfiable
by non-constant differentiable functions on a non-empty domain with an
accumulation point.
-/
lemma leibniz_product_rule_witness :
    ∃ (E : Set ℝ) (f g : ℝ → ℝ) (x₀ : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      DifferentiableWithinAt ℝ f E x₀ ∧
      DifferentiableWithinAt ℝ g E x₀ ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, g x₁ ≠ g x₂) := by
  refine ⟨Set.univ, fun x => x, fun x => x, 0, Set.mem_univ 0, ?_, ?_, ?_,
    ⟨0, Set.mem_univ 0⟩, ?_, ?_⟩
  · rw [accPt_iff_frequently, frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, hball ?_, ne_of_gt (half_pos hε), Set.mem_univ _⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  · exact differentiableWithinAt_id
  · exact differentiableWithinAt_id
  · exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩
  · exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.leibniz_product_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leibniz_product_rule

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.leibniz_product_rule_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leibniz_product_rule_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
