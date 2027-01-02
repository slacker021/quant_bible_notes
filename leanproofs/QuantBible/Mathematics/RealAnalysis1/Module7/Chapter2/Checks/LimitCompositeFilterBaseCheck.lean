import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.LimitCompositeFilterBase

/-!
# Checks for Limit of a Composite Mapping over Filter Bases

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that
the compatibility condition `∀ s ∈ B_Y, ∃ t ∈ B_X, f '' t ⊆ s` cannot be dropped from
`limit_composite_filter_base`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Principal filter basis at `0 : ℕ`, consisting only of `{0}`. -/
def zeroPointBasis : FilterBasis ℕ where
  sets := {({0} : Set ℕ)}
  nonempty := ⟨{0}, rfl⟩
  inter_sets := by
    rintro _ _ rfl rfl
    exact ⟨{0}, rfl, fun _ h => ⟨h, h⟩⟩

/-- Outer map sending `0` to `0` and all positive naturals to `e₀ ∈ ℝ^1`. -/
noncomputable def stepAtZero (m : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  if m = 0 then 0 else EuclideanSpace.single (0 : Fin 1) 1

/-- Hypothesis-sensitivity counterexample: `stepAtZero` converges to `0` along
`zeroPointBasis.filter`, but composing with `f k = k + 1` (which fails compatibility
from `compNatAtTopBasis` to `zeroPointBasis`) does not converge to `0`. -/
theorem incompatible_composite_no_limit :
    Tendsto stepAtZero zeroPointBasis.filter (nhds 0) ∧
    ¬ Tendsto (stepAtZero ∘ (fun k : ℕ => k + 1)) compNatAtTopBasis.filter (nhds 0) := by
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    refine zeroPointBasis.mem_filter_iff.mpr ⟨{0}, rfl, ?_⟩
    intro y hy
    have hy0 : y = 0 := hy
    subst hy0
    simpa [stepAtZero] using hε
  · intro hlim
    have hmem : ∀ᶠ k in compNatAtTopBasis.filter,
        dist (stepAtZero (k + 1)) 0 < (1 : ℝ) :=
      Metric.tendsto_nhds.mp hlim 1 zero_lt_one
    obtain ⟨s, hsB, hs_sub⟩ := compNatAtTopBasis.mem_filter_iff.mp hmem
    obtain ⟨n, rfl⟩ := hsB
    have hlt := hs_sub (Set.mem_Ici.mpr (le_refl n))
    simp [stepAtZero, dist_eq_norm, PiLp.norm_single] at hlt

/-- Smoke test: compatibility from `compNatAtTopBasis` to `zeroPointBasis` fails
for the shift `f k = k + 1`. -/
example : True := by
  fail_if_success
    have _ : ∀ s ∈ zeroPointBasis, ∃ t ∈ compNatAtTopBasis,
        (fun k : ℕ => k + 1) '' t ⊆ s := by
      intro s hs
      have hs0 : s = {0} := hs
      subst hs0
      exact ⟨Set.Ici 0, ⟨0, rfl⟩, by
        rintro _ ⟨k, _, rfl⟩
        exact Nat.zero_eq_succ k⟩
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
