import Mathlib

/-!
# Topological Open-Preimage Characterization of Continuity in `ℝ^n`

Formalization of the open-preimage characterization of continuity for mappings
`f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- **Topological Open-Preimage Characterization of Continuity.**
A mapping `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` is continuous on all of `ℝ^m`
if and only if the preimage `f ⁻¹' V` of every open set `V ⊆ ℝ^n` is open in `ℝ^m`. -/
theorem continuous_euclidean_iff_isOpen_preimage {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)} :
    Continuous f ↔ ∀ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V → IsOpen (f ⁻¹' V) := by
  constructor
  · intro hf V hV
    rw [Metric.isOpen_iff]
    intro a ha
    have hfa : f a ∈ V := ha
    obtain ⟨ε, hε, hballV⟩ := Metric.isOpen_iff.mp hV (f a) hfa
    obtain ⟨δ, hδ, hδball⟩ := Metric.continuous_iff.mp hf a ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx
    exact hballV (hδball x hx)
  · intro hpre
    rw [Metric.continuous_iff]
    intro a ε hε
    have hVopen : IsOpen (Metric.ball (f a) ε) := Metric.isOpen_ball
    have hpreOpen : IsOpen (f ⁻¹' Metric.ball (f a) ε) := hpre _ hVopen
    have ha : a ∈ f ⁻¹' Metric.ball (f a) ε := by
      rw [Set.mem_preimage]
      exact Metric.mem_ball_self hε
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hpreOpen a ha
    refine ⟨δ, hδ, ?_⟩
    intro x hx
    exact hball hx

/-- Non-vacuity witness for `continuous_euclidean_iff_isOpen_preimage` using the identity map
on `ℝ^2`. -/
theorem continuous_euclidean_iff_isOpen_preimage_nonvacuity :
    Continuous (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ↔
      ∀ V : Set (EuclideanSpace ℝ (Fin 2)), IsOpen V →
        IsOpen ((id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) ⁻¹' V) :=
  continuous_euclidean_iff_isOpen_preimage

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.continuous_euclidean_iff_isOpen_preimage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_euclidean_iff_isOpen_preimage

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
