-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.ClusterPt

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 2 - Rules of Differentiation
# Target: Theorem: The Linearity of Differentiation
# Markdown Proof: [[Proof of The Linearity of Differentiation]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 2, Linearity of Differentiation)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

open Filter Topology

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the linearity of differentiation on a domain `E ⊆ ℝ` at an accumulation point
`x₀ ∈ E`: if `f` and `g` have derivatives `f'` and `g'` within `E` at `x₀`, then for any
scalars `α, β : ℝ`, the linear combination `x ↦ α * f x + β * g x` has derivative
`α * f' + β * g'` within `E` at `x₀`.
-/
theorem linearity_of_differentiation
    (E : Set ℝ)
    (f g : ℝ → ℝ)
    (x₀ α β f' g' : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (hf : HasDerivWithinAt f f' E x₀)
    (hg : HasDerivWithinAt g g' E x₀) :
    HasDerivWithinAt (fun x => α * f x + β * g x) (α * f' + β * g') E x₀ := by
  -- Milestone 1: Reference membership and accumulation-point hypotheses.
  have _ : x₀ ∈ E := h_mem
  have _ : AccPt x₀ (𝓟 E) := h_acc
  -- Milestone 2: Express differentiability of f and g as difference-quotient limits.
  have hf_lim : Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 f') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hf
  have hg_lim : Tendsto (slope g x₀) (𝓝[E \ {x₀}] x₀) (𝓝 g') :=
    hasDerivWithinAt_iff_tendsto_slope.mp hg
  -- Milestone 3: Apply linearity of the limit operator to the scaled difference quotients.
  have h_comb_lim :
      Tendsto (fun x => α * slope f x₀ x + β * slope g x₀ x)
        (𝓝[E \ {x₀}] x₀) (𝓝 (α * f' + β * g')) :=
    (hf_lim.const_mul α).add (hg_lim.const_mul β)
  -- Milestone 4: Identify the difference quotient of `α * f + β * g` with the linear combination
  -- of the difference quotients of `f` and `g`, and conclude `HasDerivWithinAt`.
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have h_eq :
      slope (fun x => α * f x + β * g x) x₀ =
        fun x => α * slope f x₀ x + β * slope g x₀ x := by
    funext x
    simp only [slope_def_field]
    ring
  rw [h_eq]
  exact h_comb_lim

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `linearity_of_differentiation` are jointly satisfiable on a
non-empty domain `E = Set.univ` at `x₀ = 0`, with non-constant functions `f = id`, `g = id`,
and nonzero scalars `α = 2`, `β = 3`.
-/
lemma linearity_of_differentiation_witness :
    ∃ (E : Set ℝ) (f g : ℝ → ℝ) (x₀ : ℝ) (_α _β f' g' : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      HasDerivWithinAt f f' E x₀ ∧
      HasDerivWithinAt g g' E x₀ ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.univ, id, id, 0, 2, 3, 1, 1, Set.mem_univ 0, ?_, ?_, ?_,
    ⟨0, Set.mem_univ 0⟩, ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩⟩
  · rw [accPt_iff_clusterPt, ClusterPt]
    simpa [nhdsWithin] using (inferInstance : (𝓝[({0} : Set ℝ)ᶜ] (0 : ℝ)).NeBot)
  · exact (hasDerivAt_id 0).hasDerivWithinAt
  · exact (hasDerivAt_id 0).hasDerivWithinAt

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.linearity_of_differentiation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearity_of_differentiation

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.linearity_of_differentiation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearity_of_differentiation_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
