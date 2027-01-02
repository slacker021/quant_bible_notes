import Mathlib

/-!
# Sequential Characterization of Limits in `ℝ^m`

Formalization of the sequential characterization of limits for mappings
`f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)` at a limit point `a` of
`E ⊆ EuclideanSpace ℝ (Fin m)`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- **Sequential Characterization of Limits in `ℝ^m`.**
Let `E ⊆ EuclideanSpace ℝ (Fin m)`, let `a ∈ EuclideanSpace ℝ (Fin m)` be a limit point
of `E`, let `f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)`, and let
`A ∈ EuclideanSpace ℝ (Fin n)`. Then `f(x) → A` as `x → a` along `E \ {a}` if and only
if for every sequence `x : ℕ → EuclideanSpace ℝ (Fin m)` in `E \ {a}` converging to `a`,
we have `f(x_k) → A` as `k → ∞`. -/
theorem sequential_char_limits {m n : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin m)))
    (a : EuclideanSpace ℝ (Fin m))
    (_ha : AccPt a (𝓟 E))
    (f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n)) :
    Tendsto f (nhdsWithin a (E \ {a})) (nhds A) ↔
      ∀ x : ℕ → EuclideanSpace ℝ (Fin m),
        (∀ k, x k ∈ E \ {a}) →
        Tendsto x atTop (nhds a) →
        Tendsto (fun k => f (x k)) atTop (nhds A) := by
  constructor
  · intro hlim x hx_mem hx_lim
    have hx_within : Tendsto x atTop (nhdsWithin a (E \ {a})) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within x hx_lim
        (Eventually.of_forall hx_mem)
    exact hlim.comp hx_within
  · intro hseq
    by_contra hnot
    rw [Metric.tendsto_nhdsWithin_nhds] at hnot
    push Not at hnot
    obtain ⟨ε₀, hε₀, hbad⟩ := hnot
    have hchoose : ∀ k : ℕ, ∃ y ∈ E \ {a},
        dist y a < 1 / ((k : ℝ) + 1) ∧ ε₀ ≤ dist (f y) A := fun k =>
      hbad (1 / ((k : ℝ) + 1)) (by positivity)
    choose x hx_mem hx_dist hx_far using hchoose
    have hx_lim : Tendsto x atTop (nhds a) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
      refine ⟨N, fun k hk => ?_⟩
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hgt : 1 / δ < (k : ℝ) + 1 := by
        calc 1 / δ < (N : ℝ) := hN
          _ ≤ (k : ℝ) := by exact_mod_cast hk
          _ < (k : ℝ) + 1 := by linarith
      have hinv : 1 / ((k : ℝ) + 1) < δ := (div_lt_iff₀ hpos).mpr
        (by
          have := (div_lt_iff₀ hδ).mp hgt
          linarith)
      exact lt_trans (hx_dist k) hinv
    have hfx_lim : Tendsto (fun k => f (x k)) atTop (nhds A) :=
      hseq x hx_mem hx_lim
    rw [Metric.tendsto_atTop] at hfx_lim
    obtain ⟨N, hN⟩ := hfx_lim ε₀ hε₀
    linarith [hN N le_rfl, hx_far N]

/-- Non-vacuity witness for `sequential_char_limits` on `E = Set.univ ⊆ ℝ^1`, `a = 0`,
`f = id`, and `A = 0`. -/
theorem sequential_char_limits_nonvacuity :
    ∀ x : ℕ → EuclideanSpace ℝ (Fin 1),
      (∀ k, x k ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) \ {0}) →
      Tendsto x atTop (nhds 0) →
      Tendsto (fun k => (id (x k) : EuclideanSpace ℝ (Fin 1))) atTop (nhds 0) := by
  have ha : AccPt (0 : EuclideanSpace ℝ (Fin 1)) (𝓟 Set.univ) := by
    rw [accPt_iff_nhds]
    intro U hU
    rw [Metric.mem_nhds_iff] at hU
    obtain ⟨δ, hδ, hball⟩ := hU
    refine ⟨EuclideanSpace.single (0 : Fin 1) (δ / 2), ⟨?_, trivial⟩, ?_⟩
    · refine hball ?_
      rw [Metric.mem_ball, dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      linarith
    · intro heq
      have := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) heq
      simp at this
      linarith
  exact (sequential_char_limits Set.univ 0 ha id 0).mp
    (tendsto_id.mono_left nhdsWithin_le_nhds)

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.sequential_char_limits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sequential_char_limits

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
