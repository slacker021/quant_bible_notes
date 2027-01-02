import Mathlib

/-!
# Cauchy Criterion for the Existence of a Limit in `ℝ^n`

Formalization of the Cauchy criterion for the existence of a limit along a filter basis
`B` on a set `X` for a mapping `f : X → EuclideanSpace ℝ (Fin n)`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- **Cauchy Criterion for the Existence of a Limit in `ℝ^n`.**
Let `B` be a filter basis on `X` whose elements are all non-empty, and let
`f : X → EuclideanSpace ℝ (Fin n)`. Then `f` converges along `B.filter` to some
`A ∈ EuclideanSpace ℝ (Fin n)` if and only if for every `ε > 0` there exists `s ∈ B`
such that `f '' s` is bounded and its oscillation `Metric.diam (f '' s)` is strictly
less than `ε`. -/
theorem cauchy_criterion_limit_euclidean {X : Type*} {n : ℕ}
    (B : FilterBasis X) (hB_ne : ∀ s ∈ B, s.Nonempty)
    (f : X → EuclideanSpace ℝ (Fin n)) :
    (∃ A : EuclideanSpace ℝ (Fin n), Tendsto f B.filter (nhds A)) ↔
      ∀ ε > 0, ∃ s ∈ B, Bornology.IsBounded (f '' s) ∧ Metric.diam (f '' s) < ε := by
  constructor
  · rintro ⟨A, hlim⟩ ε hε
    have hmem : ∀ᶠ x in B.filter, dist (f x) A < ε / 3 :=
      Metric.tendsto_nhds.mp hlim (ε / 3) (by linarith)
    obtain ⟨s, hsB, hs_sub⟩ := B.mem_filter_iff.mp hmem
    have hlt : ∀ x ∈ s, dist (f x) A < ε / 3 := fun x hx => hs_sub hx
    refine ⟨s, hsB, ?_, ?_⟩
    · refine Metric.isBounded_iff_subset_closedBall A |>.mpr ⟨ε / 3, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact le_of_lt (hlt x hx)
    · have hdiam : Metric.diam (f '' s) ≤ 2 * (ε / 3) := by
        refine Metric.diam_le_of_forall_dist_le (by linarith) ?_
        rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
        calc dist (f x₁) (f x₂)
            ≤ dist (f x₁) A + dist A (f x₂) := dist_triangle _ _ _
          _ = dist (f x₁) A + dist (f x₂) A := by rw [dist_comm A (f x₂)]
          _ ≤ ε / 3 + ε / 3 := add_le_add (le_of_lt (hlt x₁ hx₁)) (le_of_lt (hlt x₂ hx₂))
          _ = 2 * (ε / 3) := by ring
      linarith
  · intro hcauchy
    have hne : B.filter.NeBot :=
      B.hasBasis.neBot_iff.mpr fun {s} hs => hB_ne s hs
    have hcf : Cauchy (Filter.map f B.filter) := by
      rw [Metric.cauchy_iff]
      refine ⟨hne.map f, ?_⟩
      intro ε hε
      obtain ⟨s, hsB, hbdd, hdiam⟩ := hcauchy ε hε
      refine ⟨f '' s, ?_, ?_⟩
      · exact Filter.image_mem_map (B.mem_filter_of_mem hsB)
      · rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
        exact lt_of_le_of_lt
          (Metric.dist_le_diam_of_mem hbdd ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, rfl⟩) hdiam
    exact CompleteSpace.complete hcf

/-- Filter basis on `ℕ` consisting of tails `Set.Ici n`. -/
def natAtTopBasis : FilterBasis ℕ where
  sets := {s | ∃ n : ℕ, s = Set.Ici n}
  nonempty := ⟨Set.Ici 0, 0, rfl⟩
  inter_sets := by
    rintro _ _ ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    exact ⟨Set.Ici (max n₁ n₂), ⟨max n₁ n₂, rfl⟩,
      fun _ hk => ⟨Set.mem_Ici.mpr (le_trans (le_max_left _ _) hk),
        Set.mem_Ici.mpr (le_trans (le_max_right _ _) hk)⟩⟩

/-- Non-vacuity witness for `cauchy_criterion_limit_euclidean` on `ℕ` with `natAtTopBasis`
and a constant function in `ℝ^2`. -/
theorem cauchy_criterion_limit_nonvacuity :
    ∃ A : EuclideanSpace ℝ (Fin 2),
      Tendsto (fun _ : ℕ => (0 : EuclideanSpace ℝ (Fin 2)))
        natAtTopBasis.filter (nhds A) := by
  have h := (cauchy_criterion_limit_euclidean natAtTopBasis
    (fun s hs => by
      obtain ⟨n, rfl⟩ := hs
      exact ⟨n, Set.mem_Ici.mpr le_rfl⟩)
    (fun _ : ℕ => (0 : EuclideanSpace ℝ (Fin 2)))).mpr
  refine h ?_
  intro ε hε
  have hsub : ((fun _ : ℕ => (0 : EuclideanSpace ℝ (Fin 2))) '' Set.Ici 0).Subsingleton := by
    rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩
    rfl
  exact ⟨Set.Ici 0, ⟨0, rfl⟩,
    (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))).mpr
      ⟨0, by rintro _ ⟨_, _, rfl⟩; simp⟩,
    by simpa [Metric.diam_subsingleton hsub] using hε⟩

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.cauchy_criterion_limit_euclidean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cauchy_criterion_limit_euclidean

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
