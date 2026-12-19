import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.SubsequencesAndInfinity

/-!
# Audit Check File: SubsequencesAndInfinity
Provides a concrete unbounded oscillating example `x n = (-1)^n * n` having a
strictly increasing subsequence tending to `+∞`, a `fail_if_success` smoke test,
and `#guard_msgs` verification.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/--
Concrete example: the unbounded oscillating sequence `x n = (-1)^n * n`
possesses a strictly increasing subsequence (the even indices `φ k = 2 * k`)
tending to `+∞`.
-/
theorem alternating_linear_has_atTop_subseq :
    ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Filter.Tendsto ((fun n : ℕ => (-1 : ℝ) ^ n * (n : ℝ)) ∘ φ) Filter.atTop Filter.atTop := by
  refine ⟨fun k => 2 * k, ?_, ?_⟩
  · intro a b hab
    dsimp only
    omega
  · rw [Filter.tendsto_atTop_atTop]
    intro c
    obtain ⟨K, hK⟩ := exists_nat_gt c
    refine ⟨K, ?_⟩
    intro k hk
    dsimp [Function.comp]
    have h_even : (-1 : ℝ) ^ (2 * k) = 1 := by
      rw [pow_mul]
      norm_num
    rw [h_even, one_mul]
    have h_K_le : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h_k_le : (k : ℝ) ≤ ((2 * k : ℕ) : ℝ) := by
      push_cast
      linarith
    linarith

-- Smoke test: `subsequences_and_infinity` does not claim every sequence has a convergent subsequence.
example : True := by
  fail_if_success
    have : ∃ (φ : ℕ → ℕ) (L : ℝ),
        StrictMono φ ∧ Filter.Tendsto ((fun n : ℕ => (n : ℝ)) ∘ φ) Filter.atTop (nhds L) :=
      subsequences_and_infinity (fun n : ℕ => (n : ℝ))
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.alternating_linear_has_atTop_subseq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alternating_linear_has_atTop_subseq

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
