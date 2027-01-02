import Mathlib

/-!
# Preservation and Union of Path-Connected Sets in `ℝ^m`

Formalization of:
1. **Proposition 1 (Preservation under continuous maps):** the continuous image of a
   path-connected subset `E ⊆ ℝ^m` under `f : ℝ^m → ℝ^n` is path-connected in `ℝ^n`.
2. **Proposition 2 (Union with common point):** for a non-empty index type `ι`, the union
   `⋃ i : ι, E i` of a family of path-connected subsets of `ℝ^m` whose intersection
   `⋂ i : ι, E i` is non-empty is path-connected in `ℝ^m`.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- **Proposition 1 (Preservation of Path-Connected Sets under Continuous Maps).**
Let `E ⊆ ℝ^m` be path-connected and `f : ℝ^m → ℝ^n` be continuous on `E`.
Then `f '' E` is path-connected in `ℝ^n`. -/
theorem isPathConnected_image_of_continuousOn {m n : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hE : IsPathConnected E) (hf : ContinuousOn f E) :
    IsPathConnected (f '' E) :=
  hE.image' hf

/-- **Proposition 2 (Union of Path-Connected Sets with Non-Empty Intersection).**
Let `ι` be a non-empty index type and `{E i}_{i : ι}` a family of path-connected subsets
of `ℝ^m` with non-empty intersection `⋂ i, E i`. Then `⋃ i, E i` is path-connected in `ℝ^m`.

Note: the explicit `[Nonempty ι]` hypothesis is essential; without it, `⋃ i : Empty, E i = ∅`
fails to be path-connected even though `⋂ i : Empty, E i = Set.univ` is non-empty. -/
theorem isPathConnected_iUnion_of_nonempty_iInter {m : ℕ} {ι : Type*} [Nonempty ι]
    {E : ι → Set (EuclideanSpace ℝ (Fin m))}
    (hE : ∀ i, IsPathConnected (E i))
    (hinter : (⋂ i, E i).Nonempty) :
    IsPathConnected (⋃ i, E i) := by
  obtain ⟨p, hp⟩ := hinter
  have hp_mem : ∀ i, p ∈ E i := Set.mem_iInter.mp hp
  refine ⟨p, Set.mem_iUnion.mpr ⟨Classical.arbitrary ι, hp_mem _⟩, ?_⟩
  intro x hx
  obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp hx
  exact ((hE i).joinedIn p (hp_mem i) x hxi).mono (Set.subset_iUnion E i)

/-- Non-vacuity witness for Proposition 1: the image of `Set.univ ⊆ ℝ^2` under `id`
is path-connected. -/
theorem witness_image_univ_pathConnected :
    IsPathConnected (id '' (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isPathConnected_image_of_continuousOn
    (isPathConnected_univ (X := EuclideanSpace ℝ (Fin 2)))
    continuous_id.continuousOn

/-- Non-vacuity witness for Proposition 2: the union of a two-element family of
`Set.univ ⊆ ℝ^2` is path-connected. -/
theorem witness_iUnion_univ_pathConnected :
    IsPathConnected (⋃ _ : Bool, (Set.univ : Set (EuclideanSpace ℝ (Fin 2)))) :=
  isPathConnected_iUnion_of_nonempty_iInter
    (fun _ => isPathConnected_univ (X := EuclideanSpace ℝ (Fin 2)))
    ⟨0, Set.mem_iInter.mpr (fun _ => Set.mem_univ 0)⟩

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isPathConnected_image_of_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_image_of_continuousOn

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isPathConnected_iUnion_of_nonempty_iInter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_iUnion_of_nonempty_iInter

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
