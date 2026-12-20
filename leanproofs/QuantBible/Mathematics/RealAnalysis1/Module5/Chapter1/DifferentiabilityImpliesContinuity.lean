-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.ClusterPt

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 1 - Differentiable Functions
# Target: Theorem: Preservation of Continuity Under Differentiability
# Markdown Proof: [[Proof that Differentiability Implies Continuity]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.2 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `E : Set ℝ` represents $E \subseteq \mathbb{R}$, `f : ℝ → ℝ` represents $f : E \to \mathbb{R}$,
  `h_mem : x₀ ∈ E` represents $x_0 \in E$, `h_acc : AccPt x₀ (𝓟 E)` represents $x_0 \in E'$,
  and `h_diff : DifferentiableWithinAt ℝ f E x₀` represents differentiability of $f$ at $x_0$
  within $E$. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1

open Filter Topology

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Proves that differentiability at an accumulation point of the domain implies
continuity at that point.
-/
theorem differentiability_implies_continuity
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (h_diff : DifferentiableWithinAt ℝ f E x₀) :
    ContinuousWithinAt f E x₀ := by
  -- Milestone 1: Retain domain membership and accumulation point hypotheses explicitly.
  have _ : x₀ ∈ E ∧ AccPt x₀ (𝓟 E) := ⟨h_mem, h_acc⟩
  -- Milestone 2: Extract the linear approximation characterization via the derivative within `E`.
  have h_has_deriv : HasDerivWithinAt f (derivWithin f E x₀) E x₀ := h_diff.hasDerivWithinAt
  -- Milestone 3: Conclude continuity within `E` from the existence of the derivative.
  exact h_has_deriv.continuousWithinAt

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `differentiability_implies_continuity` are jointly
satisfiable by a non-constant differentiable function on a non-empty domain with
an accumulation point.
-/
lemma differentiability_implies_continuity_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      DifferentiableWithinAt ℝ f E x₀ ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.univ, fun x => x, 0, Set.mem_univ 0, ?_, ?_, ⟨0, Set.mem_univ 0⟩, ?_⟩
  · rw [accPt_iff_frequently]
    rw [frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨ε / 2, hball ?_, ?_, Set.mem_univ _⟩
    · rw [Metric.mem_ball, Real.dist_eq]
      simp only [sub_zero, abs_of_pos (half_pos hε)]
      linarith
    · exact ne_of_gt (half_pos hε)
  · exact differentiableWithinAt_id
  · exact ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.differentiability_implies_continuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiability_implies_continuity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.differentiability_implies_continuity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiability_implies_continuity_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
