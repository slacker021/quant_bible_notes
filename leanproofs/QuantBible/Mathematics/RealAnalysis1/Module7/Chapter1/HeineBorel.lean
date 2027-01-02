import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 1
# Target: Theorem: Heine-Borel Characterization of Compactness in R^m
# Markdown Proof: [[Proof of the Heine-Borel Characterization of Compactness in R^m]]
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

-- Zone 4: Private Algebraic Helper Lemmas (None required)

-- Zone 5: Primary Target Theorem
/--
Heine-Borel Characterization of Compactness in $\mathbb{R}^m$:
a subset $K \subseteq \mathbb{R}^m$ is compact if and only if it is closed and bounded.
-/
theorem heine_borel
    {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m))) :
    IsCompact K ↔ IsClosed K ∧ Bornology.IsBounded K := by
  exact isCompact_iff_isClosed_bounded

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the compactness characterization of `heine_borel` is satisfied
by a non-empty, non-trivial closed and bounded subset of $\mathbb{R}^1$.
-/
lemma heine_borel_witness :
    ∃ (K : Set (EuclideanSpace ℝ (Fin 1))),
      IsCompact K ∧ IsClosed K ∧ Bornology.IsBounded K ∧ K.Nonempty ∧ K.Nontrivial := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have h_ne : x₀ ≠ x₁ := by
    intro h_eq
    have h_coord : (0 : ℝ) = (1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h_eq
    norm_num at h_coord
  let K : Set (EuclideanSpace ℝ (Fin 1)) := {x₀, x₁}
  have h_compact : IsCompact K := (Set.finite_singleton x₁ |>.insert x₀).isCompact
  have h_cb : IsClosed K ∧ Bornology.IsBounded K := (heine_borel K).mp h_compact
  exact ⟨K, h_compact, h_cb.1, h_cb.2, ⟨x₀, by simp [K]⟩,
    ⟨x₀, by simp [K], x₁, by simp [K], h_ne⟩⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.heine_borel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heine_borel

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.heine_borel_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms heine_borel_witness

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1
