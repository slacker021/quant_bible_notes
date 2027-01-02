import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.MultivariateIVT

/-!
# Checks for Multivariate Intermediate Value Theorem on Path-Connected Sets

Hypothesis-sensitivity counterexamples and `fail_if_success` smoke tests verifying that
neither path-connectedness of `E` nor continuity of `f` on `E` can be dropped.
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks

/-- Hypothesis-sensitivity counterexample: dropping path-connectedness breaks the conclusion.
On the two-point set `E = {0, 2 · e₀} ⊆ EuclideanSpace ℝ (Fin 1)`, `f x = x 0` is continuous
on `E`, with `f 0 = 0` and `f (2 · e₀) = 2`, yet no `c ∈ E` satisfies `f c = 1`. -/
theorem disconnected_counterexample :
    let a : EuclideanSpace ℝ (Fin 1) := 0
    let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {a, b}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x 0
    ContinuousOn f E ∧ a ∈ E ∧ b ∈ E ∧
      (1 : ℝ) ∈ Set.Icc (f a) (f b) ∧ ¬ ∃ c ∈ E, f c = 1 := by
  intro a b E f
  refine ⟨(EuclideanSpace.proj (0 : Fin 1)).continuous.continuousOn,
    by simp [E], by simp [E], ?_, ?_⟩
  · simp [f, a, b]
  · rintro ⟨c, hc, hfc⟩
    simp only [E, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
    rcases hc with rfl | rfl <;> simp [f, a, b] at hfc

/-- Hypothesis-sensitivity counterexample: dropping continuity breaks the conclusion.
On the path-connected set `Set.univ ⊆ EuclideanSpace ℝ (Fin 1)`, the step function
`f x = if x 0 ≤ 0 then 0 else 2` attains `0` and `2` but never `1`. -/
theorem discontinuous_counterexample :
    let a : EuclideanSpace ℝ (Fin 1) := 0
    let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => if x 0 ≤ 0 then 0 else 2
    IsPathConnected (Set.univ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      a ∈ Set.univ ∧ b ∈ Set.univ ∧
      (1 : ℝ) ∈ Set.Icc (f a) (f b) ∧ ¬ ∃ c ∈ Set.univ, f c = 1 := by
  intro a b f
  refine ⟨isPathConnected_univ, Set.mem_univ a, Set.mem_univ b, ?_, ?_⟩
  · simp [f, a, b]
    norm_num
  · rintro ⟨c, _, hfc⟩
    by_cases h : c 0 ≤ 0 <;> simp [f, h] at hfc

/-- Smoke test: `multivariate_ivt` cannot be invoked on the disconnected counterexample
without a proof of `IsPathConnected E`. -/
example :
    let a : EuclideanSpace ℝ (Fin 1) := 0
    let b : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 2
    let E : Set (EuclideanSpace ℝ (Fin 1)) := {a, b}
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => x 0
    ¬ ∃ c ∈ E, f c = 1 := by
  intro a b E f
  fail_if_success
    exact multivariate_ivt (by exact isPathConnected_univ : IsPathConnected E)
      (EuclideanSpace.proj (0 : Fin 1)).continuous.continuousOn
      (by simp [E]) (by simp [E]) (Or.inl (by simp [f, a, b]))
  exact disconnected_counterexample.2.2.2.2

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.Checks
