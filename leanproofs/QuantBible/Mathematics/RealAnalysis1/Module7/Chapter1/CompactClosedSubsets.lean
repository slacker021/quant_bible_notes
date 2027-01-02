import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact

/-!
# Volume: Mathematics / Real Analysis 1
# Chapter: Module 7 - Multivariate Functions, Limits, and Continuity / Chapter 1
# Target: Propositions 1 & 2: Closedness of Compact Sets and Compactness of Closed Subsets
# Markdown Proof: [[Proof of the Closedness of Compact Sets and Compactness of Closed Subsets]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorems 2.34–2.35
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
For a point `a ∉ K` and any `x ∈ K`, half the distance from `x` to `a` is strictly positive.
-/
private lemma half_dist_pos_of_not_mem
    {m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin m))}
    {a x : EuclideanSpace ℝ (Fin m)}
    (ha : a ∉ K)
    (hx : x ∈ K) :
    0 < (1 / 2 : ℝ) * dist x a := by
  have h_ne : x ≠ a := fun h_eq => ha (h_eq ▸ hx)
  have h_pos : 0 < dist x a := dist_pos.mpr h_ne
  linarith

-- Zone 5: Primary Target Theorems
/--
**Proposition 1**: Every compact subset $K \subseteq \mathbb{R}^m$ is closed in $\mathbb{R}^m$.
-/
theorem compact_is_closed
    {m : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin m)))
    (h_compact : IsCompact K) :
    IsClosed K := by
  -- It suffices to show that the complement Kᶜ is open.
  rw [← isOpen_compl_iff]
  -- Handle the empty and full-space cases directly.
  by_cases h_empty : K = ∅
  · rw [h_empty, compl_empty]
    exact isOpen_univ
  by_cases h_univ : K = Set.univ
  · rw [h_univ, compl_univ]
    exact isOpen_empty
  -- Assume K ≠ ∅ and Kᶜ ≠ ∅; show every a ∈ Kᶜ admits an open ball inside Kᶜ.
  rw [Metric.isOpen_iff]
  intro a ha
  have h_ne_K : K.Nonempty := Set.ne_empty_iff_nonempty.mp h_empty
  -- Step (1): r_x = (1/2) * d(x, a) > 0 for x ∈ K.
  let r : EuclideanSpace ℝ (Fin m) → ℝ := fun x => (1 / 2 : ℝ) * dist x a
  have h_r_pos : ∀ x ∈ K, 0 < r x := fun x hx => half_dist_pos_of_not_mem ha hx
  -- Open cover of K by {B(x; r_x) | x ∈ K}.
  have h_cover : K ⊆ ⋃ x ∈ K, Metric.ball x (r x) := by
    intro x hx
    refine Set.mem_iUnion₂.mpr ⟨x, hx, ?_⟩
    simpa [Metric.mem_ball] using h_r_pos x hx
  -- Step (2): Extract a finite subcover indexed by a finset s ⊆ K.
  have h_open : ∀ x : EuclideanSpace ℝ (Fin m), IsOpen (Metric.ball x (r x)) :=
    fun x => Metric.isOpen_ball
  obtain ⟨s, hs_sub, hs_fin, hs_cover⟩ :=
    h_compact.elim_finite_subcover_image (fun x _ => h_open x) h_cover
  let sf : Finset (EuclideanSpace ℝ (Fin m)) := hs_fin.toFinset
  have hsf_ne : sf.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := h_ne_K
    obtain ⟨x, hx_s, _⟩ := Set.mem_iUnion₂.mp (hs_cover hx₀)
    exact ⟨x, hs_fin.mem_toFinset.mpr hx_s⟩
  -- Step (3): Let δ = min_{x ∈ sf} r_x > 0.
  let δ : ℝ := sf.inf' hsf_ne r
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro x hx_sf
    exact h_r_pos x (hs_sub (hs_fin.mem_toFinset.mp hx_sf))
  refine ⟨δ, hδ_pos, ?_⟩
  -- Step (4): Show B(a; δ) ⊆ Kᶜ via the triangle inequality.
  intro y hy_ball hy_K
  obtain ⟨x, hx_s, hy_xball⟩ := Set.mem_iUnion₂.mp (hs_cover hy_K)
  have hx_sf : x ∈ sf := hs_fin.mem_toFinset.mpr hx_s
  have hδ_le : δ ≤ r x := Finset.inf'_le r hx_sf
  have h_ya : dist y a < δ := Metric.mem_ball.mp hy_ball
  have h_xy : dist x y < r x := by
    simpa [Metric.mem_ball, dist_comm] using hy_xball
  have h_contra : dist x a < dist x a :=
    calc
      dist x a ≤ dist x y + dist y a := dist_triangle x y a
      _ < r x + δ := add_lt_add h_xy h_ya
      _ ≤ r x + r x := by linarith
      _ = dist x a := by simp only [r]; ring
  exact lt_irrefl (dist x a) h_contra

/--
**Proposition 2**: Every closed subset $F$ of a compact set $K \subseteq \mathbb{R}^m$ is compact.
-/
theorem closed_subset_of_compact_is_compact
    {m : ℕ}
    (K F : Set (EuclideanSpace ℝ (Fin m)))
    (h_compact : IsCompact K)
    (h_sub : F ⊆ K)
    (h_closed : IsClosed F) :
    IsCompact F := by
  refine isCompact_iff_finite_subcover.mpr ?_
  intro ι U hU_open hU_cover
  -- Form the augmented open cover U' = U ∪ {Fᶜ} indexed by Option ι.
  let U' : Option ι → Set (EuclideanSpace ℝ (Fin m)) := fun o =>
    match o with
    | none => Fᶜ
    | some i => U i
  have hU'_open : ∀ o : Option ι, IsOpen (U' o) := by
    intro o
    cases o with
    | none => exact h_closed.isOpen_compl
    | some i => exact hU_open i
  -- Step (5): K ⊆ F ∪ Fᶜ ⊆ (⋃ i, U i) ∪ Fᶜ = ⋃ o, U' o.
  have hU'_cover : K ⊆ ⋃ o : Option ι, U' o := by
    intro x _
    by_cases hxF : x ∈ F
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hU_cover hxF)
      exact Set.mem_iUnion.mpr ⟨some i, hi⟩
    · exact Set.mem_iUnion.mpr ⟨none, hxF⟩
  -- Extract a finite subcover t of K from U'.
  obtain ⟨t, ht_cover⟩ := h_compact.elim_finite_subcover U' hU'_open hU'_cover
  -- Remove `none` (corresponding to G₀ = Fᶜ) to obtain a finite subcover of F from U.
  let s : Finset ι := t.filterMap id (by intro a b c ha hb; simp_all)
  refine ⟨s, ?_⟩
  intro x hxF
  -- Step (6): x ∈ F ⊆ K ⊆ ⋃ o ∈ t, U' o, and x ∉ Fᶜ so o = some i for some i ∈ s.
  obtain ⟨o, ho_t, hx_o⟩ := Set.mem_iUnion₂.mp (ht_cover (h_sub hxF))
  cases o with
  | none =>
    exact absurd hxF hx_o
  | some i =>
    refine Set.mem_iUnion₂.mpr ⟨i, ?_, hx_o⟩
    simp [s, ho_t]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `compact_is_closed` and `closed_subset_of_compact_is_compact`
are jointly satisfiable by non-empty, non-trivial sets in $\mathbb{R}^1$.
-/
lemma compact_closed_subsets_witness :
    ∃ (K F : Set (EuclideanSpace ℝ (Fin 1))),
      IsCompact K ∧ F ⊆ K ∧ IsClosed F ∧ K.Nonempty ∧ K.Nontrivial ∧ F.Nonempty := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ))
  have h_ne : x₀ ≠ x₁ := by
    intro h_eq
    have h_coord : (0 : ℝ) = (1 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h_eq
    norm_num at h_coord
  refine ⟨({x₀, x₁} : Set (EuclideanSpace ℝ (Fin 1))), {x₀}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Set.finite_singleton x₁ |>.insert x₀).isCompact
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx
    simp [hx]
  · exact isClosed_singleton
  · exact ⟨x₀, by simp⟩
  · exact ⟨x₀, by simp, x₁, by simp, h_ne⟩
  · exact ⟨x₀, rfl⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.compact_is_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compact_is_closed

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.closed_subset_of_compact_is_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closed_subset_of_compact_is_compact

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.compact_closed_subsets_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compact_closed_subsets_witness

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1
