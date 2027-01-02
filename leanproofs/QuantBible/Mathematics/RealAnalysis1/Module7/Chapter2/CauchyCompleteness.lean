import Mathlib

/-!
# Cauchy Completeness of `ℝ^n`

Formalization of the coordinatewise characterization of Cauchy sequences in
`EuclideanSpace ℝ (Fin n)` (Part 1) and the Cauchy completeness of
`EuclideanSpace ℝ (Fin n)` (Part 2).
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- **Cauchy Completeness of `ℝ^n` (Part 1: Coordinatewise Characterization).**
A sequence `y : ℕ → EuclideanSpace ℝ (Fin n)` is Cauchy if and only if each coordinate
sequence `fun k => y k i` is Cauchy in `ℝ`. -/
theorem cauchySeq_iff_coord_cauchySeq {n : ℕ}
    (y : ℕ → EuclideanSpace ℝ (Fin n)) :
    CauchySeq y ↔ ∀ i : Fin n, CauchySeq (fun k => y k i) := by
  constructor
  · intro hy i
    rw [Metric.cauchySeq_iff] at hy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hy ε hε
    refine ⟨N, fun k₁ hk₁ k₂ hk₂ => ?_⟩
    have hcoord : dist (y k₁ i) (y k₂ i) ≤ dist (y k₁) (y k₂) := by
      have h := PiLp.norm_apply_le (y k₁ - y k₂) i
      simpa [dist_eq_norm] using h
    exact lt_of_le_of_lt hcoord (hN k₁ hk₁ k₂ hk₂)
  · intro hcoord
    have hlim : ∀ i : Fin n, ∃ a : ℝ, Tendsto (fun k => y k i) atTop (nhds a) :=
      fun i => cauchySeq_tendsto_of_complete (hcoord i)
    choose a ha using hlim
    have htend_pi : Tendsto (fun k => (WithLp.equiv 2 (Fin n → ℝ)) (y k)) atTop (nhds a) :=
      tendsto_pi_nhds.mpr ha
    have htend : Tendsto y atTop (nhds ((WithLp.equiv 2 (Fin n → ℝ)).symm a)) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).continuousAt.tendsto.comp htend_pi
    exact htend.cauchySeq

/-- **Cauchy Completeness of `ℝ^n` (Part 2).**
A sequence `y : ℕ → EuclideanSpace ℝ (Fin n)` is Cauchy if and only if it converges
to some point `A : EuclideanSpace ℝ (Fin n)`. -/
theorem cauchyCompleteness_euclidean {n : ℕ}
    (y : ℕ → EuclideanSpace ℝ (Fin n)) :
    CauchySeq y ↔ ∃ A : EuclideanSpace ℝ (Fin n), Tendsto y atTop (nhds A) := by
  constructor
  · intro hy
    exact cauchySeq_tendsto_of_complete hy
  · rintro ⟨A, hA⟩
    exact hA.cauchySeq

/-- Non-vacuity witness for `cauchyCompleteness_euclidean` in `ℝ^2`. -/
theorem cauchyCompleteness_nonvacuity :
    ∃ A : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun _ : ℕ => (0 : EuclideanSpace ℝ (Fin 2))) atTop (nhds A) :=
  (cauchyCompleteness_euclidean (fun _ => 0)).mp (cauchySeq_const 0)

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.cauchySeq_iff_coord_cauchySeq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cauchySeq_iff_coord_cauchySeq

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.cauchyCompleteness_euclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cauchyCompleteness_euclidean

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
