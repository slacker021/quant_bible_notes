import Mathlib

/-!
# Bolzano-Weierstrass Theorem in `ℝ^m`

Formalization of the Bolzano-Weierstrass theorem in `EuclideanSpace ℝ (Fin m)` and
the sequential characterization of compactness.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1

/-- **Bolzano-Weierstrass Theorem in `ℝ^m` (Part 1).**
Every bounded sequence in `EuclideanSpace ℝ (Fin m)` admits a convergent subsequence. -/
theorem bolzano_weierstrass_euclidean {m : ℕ}
    (x : ℕ → EuclideanSpace ℝ (Fin m)) (R : ℝ)
    (hbounded : ∀ k, ‖x k‖ ≤ R) :
    ∃ (a : EuclideanSpace ℝ (Fin m)) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (x ∘ φ) atTop (nhds a) := by
  have hmem : ∀ k, x k ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) R := by
    intro k
    simpa [Metric.mem_closedBall, dist_zero_right] using hbounded k
  obtain ⟨a, -, φ, hφ_mono, hφ_tendsto⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin m)) R).isSeqCompact hmem
  exact ⟨a, φ, hφ_mono, hφ_tendsto⟩

/-- **Sequential Characterization of Compactness in `ℝ^m` (Part 2).**
A subset `K ⊆ EuclideanSpace ℝ (Fin m)` is compact if and only if it is sequentially compact
(every sequence in `K` has a subsequence converging to a point in `K`). -/
theorem isCompact_iff_isSeqCompact_euclidean {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m))) :
    IsCompact K ↔ IsSeqCompact K :=
  isCompact_iff_isSeqCompact

/-- Non-vacuity witness for `bolzano_weierstrass_euclidean` in `ℝ^2`. -/
theorem bolzano_weierstrass_nonvacuity :
    ∃ (a : EuclideanSpace ℝ (Fin 2)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto ((fun _ : ℕ => (0 : EuclideanSpace ℝ (Fin 2))) ∘ φ) atTop (nhds a) :=
  bolzano_weierstrass_euclidean (fun _ => 0) 0 (fun _ => by simp)

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.bolzano_weierstrass_euclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bolzano_weierstrass_euclidean

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.isCompact_iff_isSeqCompact_euclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isCompact_iff_isSeqCompact_euclidean

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1
