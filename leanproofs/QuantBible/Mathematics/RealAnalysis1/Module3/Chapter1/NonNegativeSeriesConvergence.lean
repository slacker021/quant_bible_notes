-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.WeierstrassMonotoneConvergence
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Theorem: Convergence Criterion for Series with Non-negative Terms
# Markdown Proof: [[Proof of Standard Convergence Tests]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 3, Section 3.1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Local Definitions

/-- The sequence of partial sums `s_n = ∑_{k=0}^{n-1} a_k` of a real series `∑ a_k`. -/
def partialSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, a k

-- Zone 4: Helper Lemmas

/-- Partial sums of a series with non-negative terms form a nondecreasing sequence. -/
lemma partialSum_monotone
    (a : ℕ → ℝ)
    (h_nonneg : ∀ n : ℕ, 0 ≤ a n) :
    Monotone (partialSum a) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold partialSum
  rw [Finset.sum_range_succ]
  linarith [h_nonneg n]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Convergence Criterion for Series with Non-negative Terms:
An infinite series `∑ a_n` with `a_n ≥ 0` for all `n` converges (its sequence of partial
sums has a finite limit in `ℝ`) if and only if its sequence of partial sums is bounded above.
-/
theorem non_negative_series_convergence
    (a : ℕ → ℝ)
    (h_nonneg : ∀ n : ℕ, 0 ≤ a n) :
    (∃ s : ℝ, Filter.Tendsto (partialSum a) Filter.atTop (nhds s)) ↔
      BddAbove (Set.range (partialSum a)) :=
  weierstrass_monotone_nondecreasing (partialSum a) (partialSum_monotone a h_nonneg)

/--
Explicit limit identification: when the partial sums of a non-negative series are bounded
above, they converge to `sSup (Set.range (partialSum a))`.
-/
theorem non_negative_series_tendsto_sSup
    (a : ℕ → ℝ)
    (h_nonneg : ∀ n : ℕ, 0 ≤ a n)
    (h_bdd : BddAbove (Set.range (partialSum a))) :
    Filter.Tendsto (partialSum a) Filter.atTop (nhds (sSup (Set.range (partialSum a)))) :=
  weierstrass_monotone_nondecreasing_tendsto_sSup
    (partialSum a) (partialSum_monotone a h_nonneg) h_bdd

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas

/--
Certifies that the premises of `non_negative_series_convergence` and
`non_negative_series_tendsto_sSup` are jointly satisfiable by the geometric series
`a n = (1 / 2) ^ n`, whose partial sums are bounded above by `2`.
-/
lemma non_negative_series_convergence_witness :
    ∃ a : ℕ → ℝ,
      (∀ n : ℕ, 0 ≤ a n) ∧
      BddAbove (Set.range (partialSum a)) ∧
      0 < a 0 := by
  let a : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n
  refine ⟨a, ?_, ?_, ?_⟩
  · intro n
    dsimp [a]
    positivity
  · refine ⟨2, ?_⟩
    rintro _ ⟨n, rfl⟩
    have h_bound : ∀ m : ℕ, partialSum a m ≤ 2 - 2 * (1 / 2 : ℝ) ^ m := by
      intro m
      induction m with
      | zero =>
        simp [partialSum]
      | succ m ih =>
        unfold partialSum at ih ⊢
        rw [Finset.sum_range_succ]
        have h_pow : (1 / 2 : ℝ) ^ (m + 1) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) := pow_succ _ _
        dsimp [a]
        linarith
    have h_pos : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ n := by positivity
    linarith [h_bound n]
  · dsimp [a]
    norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.non_negative_series_convergence' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms non_negative_series_convergence

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.non_negative_series_tendsto_sSup' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms non_negative_series_tendsto_sSup

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.non_negative_series_convergence_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms non_negative_series_convergence_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
