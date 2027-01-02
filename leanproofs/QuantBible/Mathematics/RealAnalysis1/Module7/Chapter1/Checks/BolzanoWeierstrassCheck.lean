import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.BolzanoWeierstrass

/-!
# Checks for Bolzano-Weierstrass Theorem in `ℝ^m`

Hypothesis-sensitivity counterexample and `fail_if_success` smoke test verifying that
boundedness cannot be dropped from `bolzano_weierstrass_euclidean`.
-/

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks

/-- Hypothesis-sensitivity counterexample: the unbounded sequence `k ↦ (k)` in `ℝ^1`
has no convergent subsequence, showing boundedness cannot be dropped from
`bolzano_weierstrass_euclidean`. -/
theorem unbounded_no_convergent_subseq :
    ¬ ∃ (a : EuclideanSpace ℝ (Fin 1)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto ((fun k : ℕ => EuclideanSpace.single (0 : Fin 1) (k : ℝ)) ∘ φ)
        atTop (nhds a) := by
  rintro ⟨a, φ, hφ_mono, hφ_tendsto⟩
  have hnorm : Tendsto (fun j => ‖EuclideanSpace.single (0 : Fin 1) ((φ j : ℕ) : ℝ)‖)
      atTop (nhds ‖a‖) :=
    hφ_tendsto.norm
  have hbound : ∀ j, ‖EuclideanSpace.single (0 : Fin 1) ((φ j : ℕ) : ℝ)‖ = (φ j : ℝ) := by
    intro j
    simp [PiLp.norm_single]
  have hreal : Tendsto (fun j => (φ j : ℝ)) atTop (nhds ‖a‖) := by
    simpa [hbound] using hnorm
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hreal 1 zero_lt_one
  let j := max N (Nat.ceil (‖a‖ + 1))
  have hjN : j ≥ N := le_max_left _ _
  have hdist : dist (φ j : ℝ) ‖a‖ < 1 := hN j hjN
  have hφ_ge : (j : ℝ) ≤ (φ j : ℝ) := by
    exact_mod_cast hφ_mono.id_le j
  have hceil : ‖a‖ + 1 ≤ (j : ℝ) := by
    have h1 : ‖a‖ + 1 ≤ (Nat.ceil (‖a‖ + 1) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (‖a‖ + 1) : ℝ) ≤ (j : ℝ) := by
      exact_mod_cast le_max_right N (Nat.ceil (‖a‖ + 1))
    linarith
  have hlt : (φ j : ℝ) - ‖a‖ < 1 := by
    have := abs_lt.mp (by simpa [Real.dist_eq] using hdist)
    exact this.2
  linarith

/-- Smoke test: boundedness cannot be discharged for an unbounded sequence. -/
example : True := by
  fail_if_success
    have _ : ∀ k : ℕ, ‖EuclideanSpace.single (0 : Fin 1) (k : ℝ)‖ ≤ (0 : ℝ) := by
      simp
  trivial

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.Checks
