import Mathlib

/-!
# Limit of a Composite Mapping over Filter Bases

Formalization of the limit of a composite mapping `g ∘ f` along filter bases `B_X` and `B_Y`
when `g` converges along `B_Y` to `A ∈ ℝ^n` and `f` satisfies the compatibility condition
`∀ s ∈ B_Y, ∃ t ∈ B_X, f '' t ⊆ s`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- **Limit of a Composite Mapping over Filter Bases.**
Let `B_X` and `B_Y` be filter bases on `X` and `Y`, respectively.
Let `g : Y → EuclideanSpace ℝ (Fin n)` satisfy `Tendsto g B_Y.filter (nhds A)`, and let
`f : X → Y` satisfy the compatibility condition that for every `s ∈ B_Y` there exists
`t ∈ B_X` with `f '' t ⊆ s`. Then `Tendsto (g ∘ f) B_X.filter (nhds A)`. -/
theorem limit_composite_filter_base {X Y : Type*} {n : ℕ}
    (B_X : FilterBasis X) (B_Y : FilterBasis Y)
    (f : X → Y) (g : Y → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n))
    (hg : Tendsto g B_Y.filter (nhds A))
    (hcompat : ∀ s ∈ B_Y, ∃ t ∈ B_X, f '' t ⊆ s) :
    Tendsto (g ∘ f) B_X.filter (nhds A) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmemY : ∀ᶠ y in B_Y.filter, dist (g y) A < ε :=
    Metric.tendsto_nhds.mp hg ε hε
  obtain ⟨s, hsB, hs_sub⟩ := B_Y.mem_filter_iff.mp hmemY
  obtain ⟨t, htB, hft_sub⟩ := hcompat s hsB
  exact B_X.mem_filter_iff.mpr ⟨t, htB, fun x hx => hs_sub (hft_sub ⟨x, hx, rfl⟩)⟩

/-- Filter basis on `ℕ` consisting of tails `Set.Ici n`. -/
def compNatAtTopBasis : FilterBasis ℕ where
  sets := {s | ∃ n : ℕ, s = Set.Ici n}
  nonempty := ⟨Set.Ici 0, 0, rfl⟩
  inter_sets := by
    rintro _ _ ⟨n₁, rfl⟩ ⟨n₂, rfl⟩
    exact ⟨Set.Ici (max n₁ n₂), ⟨max n₁ n₂, rfl⟩,
      fun _ hk => ⟨Set.mem_Ici.mpr (le_trans (le_max_left _ _) hk),
        Set.mem_Ici.mpr (le_trans (le_max_right _ _) hk)⟩⟩

/-- Non-vacuity witness for `limit_composite_filter_base` on `ℕ` with `compNatAtTopBasis`,
the shift `f k = k + 1`, and the constant function `g _ = 0` in `ℝ^2`. -/
theorem limit_composite_filter_base_nonvacuity :
    Tendsto ((fun _ : ℕ => (0 : EuclideanSpace ℝ (Fin 2))) ∘ (fun k : ℕ => k + 1))
      compNatAtTopBasis.filter (nhds 0) := by
  apply limit_composite_filter_base compNatAtTopBasis compNatAtTopBasis
    (fun k : ℕ => k + 1) (fun _ : ℕ => (0 : EuclideanSpace ℝ (Fin 2))) 0
  · exact tendsto_const_nhds
  · rintro _ ⟨m, rfl⟩
    exact ⟨Set.Ici m, ⟨m, rfl⟩, by
      rintro _ ⟨k, hk, rfl⟩
      exact Set.mem_Ici.mpr (Nat.le_trans hk (Nat.le_succ k))⟩

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.limit_composite_filter_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms limit_composite_filter_base

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
