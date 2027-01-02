import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 1
# Target: Theorem: Boundedness of Compact Subsets of R^m
# Markdown Proof: [[Proof of the Boundedness of Compact Subsets of R^m]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 2.41
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1

open Metric Set

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (None required; canonical Mathlib types used)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that every point in Euclidean space lies inside an open ball of positive
integer radius centered at a fixed point.
-/
private lemma mem_ball_nat_cover {m : ℕ} (a x : EuclideanSpace ℝ (Fin m)) :
    ∃ n : ℕ, x ∈ Metric.ball a (n : ℝ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x a)
  exact ⟨n, by simpa [Metric.mem_ball] using hn⟩

-- Zone 5: Primary Target Theorem
/--
Establishes that every compact subset of Euclidean space $\mathbb{R}^m$ is bounded.
-/
theorem compact_subsets_bounded
    {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (h_compact : IsCompact K) :
    Bornology.IsBounded K := by
  -- Milestone 1: Handle the empty set case directly.
  by_cases h_empty : K = ∅
  · rw [h_empty]
    exact Bornology.isBounded_empty
  -- Milestone 2: Fix a center point and construct the open cover by integer-radius balls.
  · let a : EuclideanSpace ℝ (Fin m) := 0
    have h_cover : K ⊆ ⋃ n : ℕ, Metric.ball a (n : ℝ) := by
      intro x _
      exact Set.mem_iUnion.mpr (mem_ball_nat_cover a x)
    -- Milestone 3: Extract a finite subcover using compactness of K.
    have h_open : ∀ n : ℕ, IsOpen (Metric.ball a (n : ℝ)) := fun n => Metric.isOpen_ball
    obtain ⟨s, h_subcover⟩ :=
      h_compact.elim_finite_subcover (fun n : ℕ => Metric.ball a (n : ℝ)) h_open h_cover
    -- Milestone 4: Take the maximum radius N and enclose K inside B(a; N).
    let N : ℕ := s.sup id
    have h_in_ball : K ⊆ Metric.ball a (N : ℝ) := by
      intro x hx
      have hx_union : x ∈ ⋃ n ∈ s, Metric.ball a (n : ℝ) := h_subcover hx
      rcases Set.mem_iUnion₂.mp hx_union with ⟨n, hn_s, hx_ball⟩
      have hn_le : n ≤ N := Finset.le_sup (f := id) hn_s
      have h_cast : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_le
      exact Metric.ball_subset_ball h_cast hx_ball
    -- Milestone 5: Bound pairwise distances via the triangle inequality to conclude boundedness.
    refine Metric.isBounded_iff.mpr ⟨2 * (N : ℝ), ?_⟩
    intro x hx y hy
    have h_xa : dist x a < (N : ℝ) := Metric.mem_ball.mp (h_in_ball hx)
    have h_ya : dist y a < (N : ℝ) := Metric.mem_ball.mp (h_in_ball hy)
    have h_ay : dist a y < (N : ℝ) := by simpa [dist_comm] using h_ya
    have h_tri : dist x y < 2 * (N : ℝ) :=
      calc
        dist x y ≤ dist x a + dist a y := dist_triangle x a y
        _ < (N : ℝ) + (N : ℝ) := add_lt_add h_xa h_ay
        _ = 2 * (N : ℝ) := by ring
    exact le_of_lt h_tri

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the compactness hypothesis of `compact_subsets_bounded` is satisfiable
by a non-empty, non-trivial subset of Euclidean space $\mathbb{R}^1$.
-/
lemma compact_subsets_bounded_witness :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))),
      IsCompact K ∧ K.Nonempty ∧ K.Nontrivial := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have h_ne : x₀ ≠ x₁ := by
    intro h_eq
    have h_coord : (0 : ℝ) = (1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h_eq
    norm_num at h_coord
  refine ⟨({x₀, x₁} : Set (EuclideanSpace ℝ (Fin 1))), ?_, ?_, ?_⟩
  · exact (Set.finite_singleton x₁ |>.insert x₀).isCompact
  · exact ⟨x₀, by simp⟩
  · exact ⟨x₀, by simp, x₁, by simp, h_ne⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.compact_subsets_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compact_subsets_bounded

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.compact_subsets_bounded_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compact_subsets_bounded_witness

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1
