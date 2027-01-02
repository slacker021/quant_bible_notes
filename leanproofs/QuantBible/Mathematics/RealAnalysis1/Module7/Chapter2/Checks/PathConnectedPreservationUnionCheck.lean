import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.PathConnectedPreservationUnion

/-!
# Checks for Preservation and Union of Path-Connected Sets in `ℝ^m`

Hypothesis-sensitivity counterexamples and `fail_if_success` smoke tests verifying that:
1. Dropping `Nonempty ι` in Proposition 2 fails (`⋃ i : Empty, E i = ∅`).
2. Dropping `(⋂ i, E i).Nonempty` in Proposition 2 fails (union of two disjoint singletons).
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Hypothesis-sensitivity counterexample (dropping `Nonempty ι`):
over `Empty`, the intersection `⋂ i : Empty, E i = Set.univ` is non-empty and every member is
vacuously path-connected, yet `⋃ i : Empty, E i = ∅` is not path-connected. -/
theorem empty_index_iUnion_not_pathConnected :
    ¬ IsPathConnected (⋃ _ : Empty, (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) := by
  intro h
  rcases h.nonempty with ⟨x, hx⟩
  simp at hx

/-- Hypothesis-sensitivity counterexample (dropping `(⋂ i, E i).Nonempty`):
the two-element family of singletons `{0}` and `{e₀}` in `ℝ^1` consists of path-connected sets
indexed by the non-empty type `Bool`, yet their union is not path-connected. -/
theorem disjoint_singletons_iUnion_not_pathConnected :
    ¬ IsPathConnected
      (⋃ b : Bool,
        if b then ({0} : Set (EuclideanSpace ℝ (Fin 1)))
        else ({EuclideanSpace.single 0 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 1)))) := by
  intro h
  have hconn := h.isConnected.isPreconnected
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 < 1 / 2}
  let V : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 / 2 < x 0}
  have hU : IsOpen U := isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hcov : (⋃ b : Bool,
      if b then ({0} : Set (EuclideanSpace ℝ (Fin 1)))
      else ({EuclideanSpace.single 0 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 1)))) ⊆ U ∪ V := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨b, hb⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hb
    · right
      change (1 : ℝ) / 2 < x 0
      rw [hb]
      simp [EuclideanSpace.single]
      norm_num
    · left
      change x 0 < (1 : ℝ) / 2
      rw [hb]
      simp
  have h0U : ((⋃ b : Bool,
      if b then ({0} : Set (EuclideanSpace ℝ (Fin 1)))
      else ({EuclideanSpace.single 0 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 1)))) ∩ U).Nonempty := by
    refine ⟨0, Set.mem_iUnion.mpr ⟨true, by simp⟩, ?_⟩
    change (0 : EuclideanSpace ℝ (Fin 1)) 0 < 1 / 2
    simp
  have h1V : ((⋃ b : Bool,
      if b then ({0} : Set (EuclideanSpace ℝ (Fin 1)))
      else ({EuclideanSpace.single 0 (1 : ℝ)} : Set (EuclideanSpace ℝ (Fin 1)))) ∩ V).Nonempty := by
    refine ⟨EuclideanSpace.single 0 (1 : ℝ), Set.mem_iUnion.mpr ⟨false, by simp⟩, ?_⟩
    change (1 : ℝ) / 2 < (EuclideanSpace.single 0 (1 : ℝ)) 0
    simp [EuclideanSpace.single]
    norm_num
  rcases hconn U V hU hV hcov h0U h1V with ⟨x, _, hxU, hxV⟩
  have hxU' : x 0 < 1 / 2 := hxU
  have hxV' : 1 / 2 < x 0 := hxV
  linarith

/-- Smoke test: `isPathConnected_iUnion_of_nonempty_iInter` cannot be applied without
a `Nonempty` instance on the index type. -/
example : ¬ IsPathConnected (⋃ _ : Empty, (Set.univ : Set (EuclideanSpace ℝ (Fin 1)))) := by
  fail_if_success
    exact isPathConnected_iUnion_of_nonempty_iInter
      (fun i => Empty.elim i)
      ⟨0, Set.mem_iInter.mpr (fun i => Empty.elim i)⟩
  exact empty_index_iUnion_not_pathConnected

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
