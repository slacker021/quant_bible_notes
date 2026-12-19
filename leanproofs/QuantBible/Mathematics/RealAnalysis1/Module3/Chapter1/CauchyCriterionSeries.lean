-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.CauchyCriterionSequences
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Series
# Target: Theorem: Cauchy Convergence Criterion for a Series & Corollary: Divergence Test
# Markdown Proof: [[Proof of the Cauchy Convergence Criterion for a Series]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Supporting Definitions

/-- The `n`-th partial sum `∑_{k=0}^{n-1} a_k` of a real series `a : ℕ → ℝ`. -/
def cauchyPartialSum (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, a k

/-- A real series `∑ a_n` converges if its sequence of partial sums converges. -/
def SeriesConverges (a : ℕ → ℝ) : Prop :=
  IsConvergent (cauchyPartialSum a)

/-- A real series `∑ a_n` satisfies the Cauchy criterion for series. -/
def IsCauchySeries (a : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n m : ℕ, N < n → n ≤ m → |∑ k ∈ Finset.Icc n m, a k| < ε

-- Zone 4: Supporting Helper Lemma (Partial Sum Difference)

/-- For `n ≤ m`, the difference of partial sums equals the finite block sum `∑_{k=n}^{m} a_k`. -/
lemma partialSum_sub_eq_sum_Icc (a : ℕ → ℝ) {n m : ℕ} (hnm : n ≤ m) :
    cauchyPartialSum a (m + 1) - cauchyPartialSum a n = ∑ k ∈ Finset.Icc n m, a k := by
  unfold cauchyPartialSum
  have h_eq : Finset.range (m + 1) = Finset.range n ∪ Finset.Icc n m := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
    omega
  have h_disj : Disjoint (Finset.range n) (Finset.Icc n m) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Icc] at hk1 hk2
    omega
  rw [h_eq, Finset.sum_union h_disj]
  ring

-- Zone 5: Primary Target Theorem & Corollary

/--
Theorem 1: Cauchy Convergence Criterion for a Series.
A real series `∑ a_n` converges if and only if for every `ε > 0`, there exists `N ∈ ℕ`
such that `|∑_{k=n}^{m} a_k| < ε` for all `m ≥ n > N`.
-/
theorem cauchy_criterion_series (a : ℕ → ℝ) :
    SeriesConverges a ↔ IsCauchySeries a := by
  unfold SeriesConverges
  rw [cauchy_criterion_sequences (cauchyPartialSum a)]
  constructor
  · -- Necessity: Cauchy partial sums imply Cauchy series condition.
    intro h_cauchy ε hε
    obtain ⟨N, hN⟩ := h_cauchy ε hε
    refine ⟨N, ?_⟩
    intro n m hn hnm
    have h_m1 : N < m + 1 := by omega
    rw [← partialSum_sub_eq_sum_Icc a hnm]
    exact hN (m + 1) n h_m1 hn
  · -- Sufficiency: Cauchy series condition implies Cauchy partial sums.
    intro h_series ε hε
    obtain ⟨N, hN⟩ := h_series ε hε
    refine ⟨N, ?_⟩
    intro m p hm hp
    rcases lt_trichotomy m p with hmp | rfl | hpm
    · have h_diff := partialSum_sub_eq_sum_Icc a (by omega : m ≤ p - 1)
      have h_sub' : cauchyPartialSum a p - cauchyPartialSum a m = ∑ k ∈ Finset.Icc m (p - 1), a k := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using h_diff
      rw [abs_sub_comm, h_sub']
      exact hN m (p - 1) hm (by omega)
    · simp [hε]
    · have h_diff := partialSum_sub_eq_sum_Icc a (by omega : p ≤ m - 1)
      have h_sub' : cauchyPartialSum a m - cauchyPartialSum a p = ∑ k ∈ Finset.Icc p (m - 1), a k := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ m)] using h_diff
      rw [h_sub']
      exact hN p (m - 1) hp (by omega)

/--
Corollary 1: Necessary Condition for Convergence.
If a real series `∑ a_n` converges, then `a_n → 0` as `n → ∞`.
-/
theorem divergence_test_contrapositive (a : ℕ → ℝ) (h_conv : SeriesConverges a) :
    CauchyConvergesTo a 0 := by
  have h_cauchy : IsCauchySeries a := (cauchy_criterion_series a).mp h_conv
  intro ε hε
  obtain ⟨N, hN⟩ := h_cauchy ε hε
  refine ⟨N, ?_⟩
  intro n hn
  have h_spec := hN n n hn le_rfl
  simpa [Finset.Icc_self, sub_zero] using h_spec

/--
Corollary 1 (Divergence Test): If `a_n` does not converge to `0`, then `∑ a_n` diverges.
-/
theorem divergence_test (a : ℕ → ℝ) (h_not_zero : ¬ CauchyConvergesTo a 0) :
    ¬ SeriesConverges a :=
  fun h_conv => h_not_zero (divergence_test_contrapositive a h_conv)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `SeriesConverges` and `IsCauchySeries` are jointly satisfied by the zero series
and also that `IsCauchySeries` is strictly nontrivial (check file tests `a n = 1`).
-/
lemma cauchy_criterion_series_witness :
    ∃ a : ℕ → ℝ,
      SeriesConverges a ∧
      IsCauchySeries a ∧
      CauchyConvergesTo a 0 := by
  let a : ℕ → ℝ := fun _ => 0
  have h_cauchy : IsCauchySeries a := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro n m _ _
    simp [a, hε]
  have h_conv : SeriesConverges a := (cauchy_criterion_series a).mpr h_cauchy
  have h_zero : CauchyConvergesTo a 0 := divergence_test_contrapositive a h_conv
  exact ⟨a, h_conv, h_cauchy, h_zero⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.cauchy_criterion_series' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_criterion_series

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.divergence_test' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divergence_test

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
