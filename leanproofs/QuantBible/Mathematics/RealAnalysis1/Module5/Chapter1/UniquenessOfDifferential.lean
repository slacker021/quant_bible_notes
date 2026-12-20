-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.ClusterPt

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 1 - Differentiable Functions
# Target: Proposition: Uniqueness of the Differential
# Markdown Proof: [[Proof of the Uniqueness of the Differential and Derivative]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 1, Uniqueness of the Differential)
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
Establishes the uniqueness of the Fréchet differential (and consequently the scalar derivative)
of a real-valued function `f : ℝ → ℝ` at an accumulation point `x₀ ∈ E` of its domain `E ⊆ ℝ`.
-/
theorem uniqueness_of_differential
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x₀ : ℝ)
    (h_mem : x₀ ∈ E)
    (h_acc : AccPt x₀ (𝓟 E))
    (L₁ L₂ : ℝ →L[ℝ] ℝ)
    (h₁ : HasFDerivWithinAt f L₁ E x₀)
    (h₂ : HasFDerivWithinAt f L₂ E x₀) :
    L₁ = L₂ := by
  -- Milestone 1: Reference membership premise and extract non-emptiness of the punctured
  -- neighborhood filter from the accumulation point hypothesis.
  have _ : x₀ ∈ E := h_mem
  have h_neBot : (𝓝[E \ {x₀}] x₀).NeBot := by
    rw [accPt_iff_clusterPt, ClusterPt] at h_acc
    simpa [nhdsWithin, Set.sdiff_eq, inf_comm, inf_left_comm, inf_assoc] using h_acc
  -- Milestone 2: Extract scalar derivative representations A₁ = L₁ 1 and A₂ = L₂ 1.
  have h_deriv₁ : HasDerivWithinAt f (L₁ 1) E x₀ := h₁.hasDerivWithinAt
  have h_deriv₂ : HasDerivWithinAt f (L₂ 1) E x₀ := h₂.hasDerivWithinAt
  -- Milestone 3: Express both derivatives as limits of the slope along 𝓝[E \ {x₀}] x₀.
  have h_lim₁ : Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 (L₁ 1)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp h_deriv₁
  have h_lim₂ : Tendsto (slope f x₀) (𝓝[E \ {x₀}] x₀) (𝓝 (L₂ 1)) :=
    hasDerivWithinAt_iff_tendsto_slope.mp h_deriv₂
  -- Milestone 4: Apply uniqueness of limits in the Hausdorff space ℝ to obtain L₁ 1 = L₂ 1.
  have h_eq_one : L₁ 1 = L₂ 1 := by
    have := h_neBot
    exact tendsto_nhds_unique h_lim₁ h_lim₂
  -- Milestone 5: Conclude equality of continuous linear functionals by ℝ-linearity.
  apply ContinuousLinearMap.ext
  intro h
  calc
    L₁ h = L₁ (h • (1 : ℝ)) := by rw [smul_eq_mul, mul_one]
    _ = h • L₁ 1 := L₁.map_smul h 1
    _ = h • L₂ 1 := by rw [h_eq_one]
    _ = L₂ (h • (1 : ℝ)) := (L₂.map_smul h 1).symm
    _ = L₂ h := by rw [smul_eq_mul, mul_one]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `uniqueness_of_differential` are jointly satisfiable by a
non-constant function (`id`) on `Set.univ` at `x₀ = 0`, where `Set.univ` is non-empty and
`L₁ = L₂ = ContinuousLinearMap.id ℝ ℝ`.
-/
lemma uniqueness_of_differential_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x₀ : ℝ) (L₁ L₂ : ℝ →L[ℝ] ℝ),
      x₀ ∈ E ∧
      AccPt x₀ (𝓟 E) ∧
      HasFDerivWithinAt f L₁ E x₀ ∧
      HasFDerivWithinAt f L₂ E x₀ ∧
      E.Nonempty ∧
      (∃ x₁ ∈ E, ∃ x₂ ∈ E, f x₁ ≠ f x₂) := by
  refine ⟨Set.univ, id, 0, ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ,
    Set.mem_univ 0, ?_, ?_, ?_, ⟨0, Set.mem_univ 0⟩,
    ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num⟩⟩
  · rw [accPt_iff_clusterPt, ClusterPt]
    simpa [nhdsWithin] using (inferInstance : (𝓝[({0} : Set ℝ)ᶜ] (0 : ℝ)).NeBot)
  · exact (hasFDerivAt_id 0).hasFDerivWithinAt
  · exact (hasFDerivAt_id 0).hasFDerivWithinAt

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.uniqueness_of_differential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_differential

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.uniqueness_of_differential_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_differential_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
