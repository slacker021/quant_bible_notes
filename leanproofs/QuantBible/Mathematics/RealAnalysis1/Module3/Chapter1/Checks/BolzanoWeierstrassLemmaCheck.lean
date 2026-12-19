import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BolzanoWeierstrassLemma

/-!
# Audit Check File: BolzanoWeierstrassLemma
Provides sensitivity counterexample (unbounded sequence `x n = n` has no convergent
subsequence), `fail_if_success` smoke test, and `#guard_msgs` verification.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks

/--
Sensitivity counterexample: the unbounded sequence `x n = (n : ℝ)` has no convergent subsequence.
Thus the boundedness hypothesis in `bolzano_weierstrass_lemma` is essential.
-/
theorem unbounded_sequence_no_convergent_subseq :
    ¬ ∃ (φ : ℕ → ℕ) (L : ℝ),
        StrictMono φ ∧ Filter.Tendsto ((fun n : ℕ => (n : ℝ)) ∘ φ) Filter.atTop (nhds L) := by
  rintro ⟨φ, L, h_strict, h_tendsto⟩
  rw [Metric.tendsto_atTop] at h_tendsto
  rcases h_tendsto 1 (by norm_num) with ⟨N, hN⟩
  obtain ⟨K, hK⟩ := exists_nat_gt (|L| + 1)
  let k : ℕ := max N K
  have h_dist : |(φ k : ℝ) - L| < 1 := by
    simpa [Real.dist_eq, Function.comp] using hN k (le_max_left N K)
  have h_ge : (k : ℝ) ≤ (φ k : ℝ) := by
    exact_mod_cast h_strict.id_le k
  have h_K_le : (K : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_max_right N K
  have h_abs : L ≤ |L| := le_abs_self L
  have h_sub : (φ k : ℝ) - L < 1 := (abs_lt.mp h_dist).2
  linarith

-- Smoke test: `bolzano_weierstrass_lemma` cannot be applied to `fun n => (n : ℝ)` without `BddAbove`.
example : True := by
  fail_if_success
    have : ∃ (φ : ℕ → ℕ) (L : ℝ),
        StrictMono φ ∧ Filter.Tendsto ((fun n : ℕ => (n : ℝ)) ∘ φ) Filter.atTop (nhds L) :=
      bolzano_weierstrass_lemma (fun n : ℕ => (n : ℝ)) ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩ (by assumption)
  trivial

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks.unbounded_sequence_no_convergent_subseq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unbounded_sequence_no_convergent_subseq

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.Checks
