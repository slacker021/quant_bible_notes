import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 1
# Target: Theorem: Cantor's Nested Compact Sets Theorem
# Markdown Proof: [[Proof of Cantor's Nested Compact Sets Theorem]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Cor. to Thm. 2.36
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The sequence is indexed by `ℕ` (0-based, equivalent to 1-based by index shift).
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1

open Metric Set Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (None required; canonical Mathlib types used)

-- Zone 4: Private Helper Lemmas (None required)

-- Zone 5: Primary Target Theorems
/--
Cantor's Nested Compact Sets Theorem (Part 1): Every nested sequence of non-empty compact
subsets of Euclidean space $\mathbb{R}^m$ has a non-empty intersection.
-/
theorem cantor_nested_compact_nonempty
    {m : ℕ}
    (K : ℕ → Set (EuclideanSpace ℝ (Fin m)))
    (h_nonempty : ∀ n, (K n).Nonempty)
    (h_compact : ∀ n, IsCompact (K n))
    (h_nested : Antitone K) :
    (⋂ n, K n).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  -- Define the open complements G_n = (K_n)ᶜ.
  let G : ℕ → Set (EuclideanSpace ℝ (Fin m)) := fun n => (K n)ᶜ
  have h_open : ∀ n : ℕ, IsOpen (G n) := fun n => (h_compact n).isClosed.isOpen_compl
  -- By De Morgan's law, the G_n cover all of ℝ^m, and in particular K 0.
  have h_cover : K 0 ⊆ ⋃ n : ℕ, G n := by
    have h_univ : ⋃ n : ℕ, G n = Set.univ := by
      simp [G, ← Set.compl_iInter, h_empty]
    rw [h_univ]
    exact Set.subset_univ _
  -- By compactness of K 0, extract a finite subcover indexed by a finset s.
  obtain ⟨s, h_subcover⟩ := (h_compact 0).elim_finite_subcover G h_open h_cover
  -- Set N = max s and derive a contradiction with the non-emptiness of K N.
  let N : ℕ := s.sup id
  obtain ⟨x, hxN⟩ := h_nonempty N
  have hx0 : x ∈ K 0 := h_nested (Nat.zero_le N) hxN
  have hx_union : x ∈ ⋃ n ∈ s, G n := h_subcover hx0
  rcases Set.mem_iUnion₂.mp hx_union with ⟨n, hn_s, hx_Gn⟩
  have hn_le : n ≤ N := Finset.le_sup (f := id) hn_s
  have hx_Kn : x ∈ K n := h_nested hn_le hxN
  exact hx_Gn hx_Kn

/--
Cantor's Nested Compact Sets Theorem (Part 2): If, in addition, the diameters of the
nested non-empty compact sets converge to $0$, their intersection consists of a unique point.
-/
theorem cantor_nested_compact_singleton
    {m : ℕ}
    (K : ℕ → Set (EuclideanSpace ℝ (Fin m)))
    (h_nonempty : ∀ n, (K n).Nonempty)
    (h_compact : ∀ n, IsCompact (K n))
    (h_nested : Antitone K)
    (h_diam : Tendsto (fun n => Metric.diam (K n)) atTop (nhds 0)) :
    ∃! x : EuclideanSpace ℝ (Fin m), x ∈ ⋂ n, K n := by
  obtain ⟨x₀, hx₀⟩ := cantor_nested_compact_nonempty K h_nonempty h_compact h_nested
  refine ⟨x₀, hx₀, ?_⟩
  intro y hy
  have h_le : ∀ n : ℕ, dist y x₀ ≤ Metric.diam (K n) := fun n =>
    Metric.dist_le_diam_of_mem (h_compact n).isBounded
      (Set.mem_iInter.mp hy n) (Set.mem_iInter.mp hx₀ n)
  have h_le_zero : dist y x₀ ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds h_diam (Eventually.of_forall h_le)
  exact dist_eq_zero.mp (le_antisymm h_le_zero dist_nonneg)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `cantor_nested_compact_singleton` are satisfiable
by the nested closed balls $\overline{B}(0, 1/(n+1)) \subset \mathbb{R}^1$.
-/
lemma cantor_nested_compact_witness :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin 1)),
      (∀ n, (K n).Nonempty) ∧
      (∀ n, IsCompact (K n)) ∧
      Antitone K ∧
      Tendsto (fun n => Metric.diam (K n)) atTop (nhds 0) := by
  let K : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun n => Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) (1 / ((n : ℝ) + 1))
  refine ⟨K, ?_, ?_, ?_, ?_⟩
  · intro n
    refine ⟨0, ?_⟩
    simp only [K, Metric.mem_closedBall, dist_self]
    positivity
  · intro n
    exact isCompact_closedBall 0 _
  · intro i j hij x hx
    simp only [K, Metric.mem_closedBall] at hx ⊢
    have h_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have h_le : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
    exact le_trans hx (one_div_le_one_div_of_le h_pos h_le)
  · have h_upper : ∀ n : ℕ, Metric.diam (K n) ≤ 2 * (1 / ((n : ℝ) + 1)) := fun n =>
      Metric.diam_closedBall (by positivity)
    have h_tendsto : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 : ℝ)
    exact squeeze_zero (fun n => Metric.diam_nonneg) h_upper h_tendsto

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.cantor_nested_compact_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cantor_nested_compact_nonempty

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.cantor_nested_compact_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cantor_nested_compact_singleton

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.cantor_nested_compact_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cantor_nested_compact_witness

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1
