import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.UniquenessBoundedLimits

/-!
# Checks for Uniqueness and Ultimate Boundedness of Limits in `ℝ^n`

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that
the proper-filter hypothesis `[NeBot ℱ]` cannot be dropped from `limit_unique_euclidean`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Hypothesis-sensitivity counterexample: along the improper filter `⊥ : Filter ℕ`,
the constant zero map in `ℝ^1` tends to both `0` and `e₀`, which are distinct. -/
theorem bot_filter_limit_not_unique :
    let f : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ => 0
    let A₁ : EuclideanSpace ℝ (Fin 1) := 0
    let A₂ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    Tendsto f ⊥ (nhds A₁) ∧ Tendsto f ⊥ (nhds A₂) ∧ A₁ ≠ A₂ := by
  refine ⟨tendsto_bot, tendsto_bot, ?_⟩
  intro h
  have h0 : (0 : ℝ) = 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp at this
  norm_num at h0

/-- Smoke test: `limit_unique_euclidean` cannot be applied to the improper filter `⊥`
because `NeBot ⊥` does not hold. -/
example : True := by
  fail_if_success
    have _ : (0 : EuclideanSpace ℝ (Fin 1)) =
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ) :=
      limit_unique_euclidean (ℱ := (⊥ : Filter ℕ))
        (f := fun _ => 0) tendsto_bot tendsto_bot
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
