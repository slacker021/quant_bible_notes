-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.ClusterPt

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Differentiation Rules and Algebra
# Target: Theorem: The Chain Rule
# Markdown Proof: [[Proof of The Chain Rule]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.5 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `X Y : Set ℝ` represent $X, Y \subseteq \mathbb{R}$, `f g : ℝ → ℝ` with
  `h_maps : Set.MapsTo f X Y` represent $f : X \to Y$ and $g : Y \to \mathbb{R}$,
  `x₀ : ℝ` with `h_mem : x₀ ∈ X` and `h_acc : AccPt x₀ (𝓟 X)` represents $x_0 \in X \cap X'$,
  `hy_acc : AccPt (f x₀) (𝓟 Y)` represents $y_0 := f(x_0) \in Y \cap Y'$,
  and `hf : DifferentiableWithinAt ℝ f X x₀`, `hg : DifferentiableWithinAt ℝ g Y (f x₀)` represent
  differentiability of $f$ at $x_0$ within $X$ and of $g$ at $y_0$ within $Y$.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

open Filter Topology

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Proves the Chain Rule: if `f` maps `X` into `Y`, `x₀ ∈ X` is an accumulation
point of `X`, `f x₀` is an accumulation point of `Y`, `f` is differentiable at
`x₀` within `X`, and `g` is differentiable at `f x₀` within `Y`, then `g ∘ f`
has derivative `g'(f(x₀)) * f'(x₀)` at `x₀` within `X`.
-/
theorem chain_rule
    (X Y : Set ℝ)
    (f g : ℝ → ℝ)
    (x₀ : ℝ)
    (h_maps : Set.MapsTo f X Y)
    (h_mem : x₀ ∈ X)
    (h_acc : AccPt x₀ (𝓟 X))
    (hy_acc : AccPt (f x₀) (𝓟 Y))
    (hf : DifferentiableWithinAt ℝ f X x₀)
    (hg : DifferentiableWithinAt ℝ g Y (f x₀)) :
    HasDerivWithinAt
      (g ∘ f)
      (derivWithin g Y (f x₀) * derivWithin f X x₀)
      X x₀ := by
  -- Milestone 1: Retain domain membership and accumulation point hypotheses explicitly.
  have _ : x₀ ∈ X ∧ AccPt x₀ (𝓟 X) ∧ AccPt (f x₀) (𝓟 Y) := ⟨h_mem, h_acc, hy_acc⟩
  -- Milestone 2: Extract `HasDerivWithinAt` witnesses for `f` at `x₀` and `g` at `f x₀`.
  have h_f : HasDerivWithinAt f (derivWithin f X x₀) X x₀ := hf.hasDerivWithinAt
  have h_g : HasDerivWithinAt g (derivWithin g Y (f x₀)) Y (f x₀) := hg.hasDerivWithinAt
  -- Milestone 3: Apply the chain rule for derivatives within sets.
  exact h_g.comp x₀ h_f h_maps

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `chain_rule` are jointly satisfiable by
non-constant differentiable functions on non-empty domains with accumulation points.
-/
lemma chain_rule_witness :
    ∃ (X Y : Set ℝ) (f g : ℝ → ℝ) (x₀ : ℝ),
      Set.MapsTo f X Y ∧
      x₀ ∈ X ∧
      AccPt x₀ (𝓟 X) ∧
      AccPt (f x₀) (𝓟 Y) ∧
      DifferentiableWithinAt ℝ f X x₀ ∧
      DifferentiableWithinAt ℝ g Y (f x₀) ∧
      X.Nonempty ∧
      Y.Nonempty ∧
      (∃ x₁ ∈ X, ∃ x₂ ∈ X, f x₁ ≠ f x₂) ∧
      (∃ y₁ ∈ Y, ∃ y₂ ∈ Y, g y₁ ≠ g y₂) := by
  refine ⟨Set.univ, Set.univ, fun x => x, fun y => y, 0, Set.mapsTo_univ _ _,
    Set.mem_univ 0, ?_, ?_, ?_, ?_, ⟨0, Set.mem_univ 0⟩, ⟨0, Set.mem_univ 0⟩, ?_, ?_⟩
  · rw [accPt_iff_frequently, frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, hball ?_, ne_of_gt (half_pos hε), Set.mem_univ _⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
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
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.chain_rule' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chain_rule

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.chain_rule_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chain_rule_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
