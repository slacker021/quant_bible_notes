-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.ClusterPt

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 1 - Differentiable Functions
# Target: Theorem: Equivalence of Differentiability and Derivative Existence
# Markdown Proof: [[Proof of the Equivalence of Differentiability and Derivative Existence]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 1, Master Equivalence Theorem)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1

open Filter Topology

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the one-dimensional equivalence between pointwise Fréchet differentiability
with differential `df(x₀)(h) = A * h` (`A • ContinuousLinearMap.id ℝ ℝ`) and existence of
the finite derivative `f'(x₀) = A` as the limit of the difference quotient (`slope f x₀`)
along the punctured neighborhood filter `𝓝[E \ {x₀}] x₀`, for `f : ℝ → ℝ` at an
accumulation point `x₀ ∈ E` of `E ⊆ ℝ`.
-/
theorem equivalence_differentiability_derivative
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (A : ℝ) :
    HasFDerivWithinAt f (A • ContinuousLinearMap.id ℝ ℝ) E x₀ ↔
      Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 A) := by
  -- Milestone 1: Reference membership and accumulation-point hypotheses.
  have _ : x₀ ∈ E := h_mem
  have _ : AccPt x₀ (𝓟 E) := h_acc
  -- Milestone 2: Prove necessity (Fréchet differentiability ⇒ difference quotient limit).
  constructor
  · intro h_fderiv
    have h_deriv : HasDerivWithinAt f ((A • ContinuousLinearMap.id ℝ ℝ) 1) E x₀ :=
      h_fderiv.hasDerivWithinAt
    have h_val : (A • ContinuousLinearMap.id ℝ ℝ) 1 = A := by simp
    rw [h_val] at h_deriv
    exact hasDerivWithinAt_iff_tendsto_slope.mp h_deriv
  -- Milestone 3: Prove sufficiency (difference quotient limit ⇒ Fréchet differentiability).
  · intro h_slope
    have h_deriv : HasDerivWithinAt f A E x₀ :=
      hasDerivWithinAt_iff_tendsto_slope.mpr h_slope
    have h_fderiv : HasFDerivWithinAt f (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) A) E x₀ :=
      h_deriv.hasFDerivWithinAt
    have h_eq : ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) A =
        A • ContinuousLinearMap.id ℝ ℝ := by
      apply ContinuousLinearMap.ext
      intro h
      simp [mul_comm]
    rwa [h_eq] at h_fderiv

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `equivalence_differentiability_derivative` are jointly
satisfiable by a non-constant function (`id`) on `Set.univ` at `x₀ = 0` with `A = 1`.
-/
lemma equivalence_differentiability_derivative_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ A : ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      HasFDerivWithinAt f (A • ContinuousLinearMap.id ℝ ℝ) E x₀ ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.univ, id, 0, 1, Set.mem_univ 0, ?_, ?_, ⟨0, Set.mem_univ 0⟩,
    ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩⟩
  · rw [accPt_iff_clusterPt, ClusterPt]
    simpa [nhdsWithin] using (inferInstance : (𝓝[({0} : Set ℝ)ᶜ] (0 : ℝ)).NeBot)
  · rw [one_smul]
    exact (hasFDerivAt_id (0 : ℝ)).hasFDerivWithinAt

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.equivalence_differentiability_derivative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_differentiability_derivative

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.equivalence_differentiability_derivative_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equivalence_differentiability_derivative_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
