-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BolzanoWeierstrassLemma
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Lemma: Subsequences and Infinity
# Markdown Proof: [[Proof that a Convergent Subsequence or Subsequence Tending to Infinity Can be Constructed From a Sequence of Real Numbers]]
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

-- Zone 3: Local Helper Definitions and Lemmas

/--
Sub-case 2A helper: any real sequence that is not bounded above possesses a
strictly increasing subsequence tending to `+∞`.
-/
private lemma exists_subseq_tendsto_atTop_of_not_bddAbove
    (x : ℕ → ℝ)
    (h_unbdd : ¬ BddAbove (Set.range x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop Filter.atTop := by
  have h_ex : ∀ M : ℝ, ∃ n : ℕ, M < x n := by
    intro M
    by_contra h_all
    push Not at h_all
    apply h_unbdd
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact h_all n
  let bound : ℕ → ℕ → ℝ := fun k n =>
    max ((Finset.range (n + 1)).sup' (by simp) x) ((k : ℝ) + 1)
  let φ : ℕ → ℕ := fun k =>
    Nat.rec (Classical.choose (h_ex 0))
      (fun k n => Classical.choose (h_ex (bound k n))) k
  have h_gt_bound : ∀ k : ℕ, bound k (φ k) < x (φ (k + 1)) := by
    intro k
    exact Classical.choose_spec (h_ex (bound k (φ k)))
  have h_lt : ∀ k : ℕ, φ k < φ (k + 1) := by
    intro k
    by_contra h_not_lt
    push Not at h_not_lt
    have h_mem : φ (k + 1) ∈ Finset.range (φ k + 1) := Finset.mem_range.mpr (by omega)
    have h_le_sup : x (φ (k + 1)) ≤ (Finset.range (φ k + 1)).sup' (by simp) x :=
      Finset.le_sup' x h_mem
    have h_le_bound : x (φ (k + 1)) ≤ bound k (φ k) :=
      le_trans h_le_sup (le_max_left _ _)
    linarith [h_gt_bound k]
  have h_strict : StrictMono φ := strictMono_nat_of_lt_succ h_lt
  have h_lower : ∀ k : ℕ, (k : ℝ) < x (φ k) := by
    intro k
    cases k with
    | zero =>
      have h0 : (0 : ℝ) < x (φ 0) := Classical.choose_spec (h_ex 0)
      simpa using h0
    | succ k =>
      have h_le : ((k : ℝ) + 1) ≤ bound k (φ k) := le_max_right _ _
      have h_gt : bound k (φ k) < x (φ (k + 1)) := h_gt_bound k
      push_cast
      linarith
  have h_tendsto : Filter.Tendsto (x ∘ φ) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro c
    obtain ⟨K, hK⟩ := exists_nat_gt c
    refine ⟨K, ?_⟩
    intro k hk
    have h_K_le : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h_lt_x : (k : ℝ) < x (φ k) := h_lower k
    dsimp [Function.comp]
    linarith
  exact ⟨φ, h_strict, h_tendsto⟩

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Lemma: Subsequences and Infinity.
Every sequence of real numbers contains either a convergent subsequence or a
subsequence tending to `+∞` or `-∞`.
-/
theorem subsequences_and_infinity (x : ℕ → ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ L : ℝ, Filter.Tendsto (x ∘ φ) Filter.atTop (nhds L)) ∨
        Filter.Tendsto (x ∘ φ) Filter.atTop Filter.atTop ∨
        Filter.Tendsto (x ∘ φ) Filter.atTop Filter.atBot) := by
  by_cases h_bdd : BddBelow (Set.range x) ∧ BddAbove (Set.range x)
  · -- Case 1: `x` is bounded; apply Bolzano-Weierstrass.
    rcases bolzano_weierstrass_lemma x h_bdd.1 h_bdd.2 with ⟨φ, L, h_strict, h_conv⟩
    exact ⟨φ, h_strict, Or.inl ⟨L, h_conv⟩⟩
  · -- Case 2: `x` is unbounded.
    by_cases h_above : BddAbove (Set.range x)
    · -- Sub-case 2B: `x` is unbounded below.
      have h_not_below : ¬ BddBelow (Set.range x) := fun h_below => h_bdd ⟨h_below, h_above⟩
      have h_neg_not_above : ¬ BddAbove (Set.range (fun n => -x n)) := by
        rintro ⟨M, hM⟩
        apply h_not_below
        refine ⟨-M, ?_⟩
        rintro _ ⟨n, rfl⟩
        have h_le : -x n ≤ M := hM ⟨n, rfl⟩
        linarith
      rcases exists_subseq_tendsto_atTop_of_not_bddAbove (fun n => -x n) h_neg_not_above with
        ⟨φ, h_strict, h_top⟩
      have h_bot : Filter.Tendsto (x ∘ φ) Filter.atTop Filter.atBot :=
        Filter.tendsto_neg_atTop_iff.mp h_top
      exact ⟨φ, h_strict, Or.inr (Or.inr h_bot)⟩
    · -- Sub-case 2A: `x` is unbounded above.
      rcases exists_subseq_tendsto_atTop_of_not_bddAbove x h_above with ⟨φ, h_strict, h_top⟩
      exact ⟨φ, h_strict, Or.inr (Or.inl h_top)⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas

/--
Certifies that `subsequences_and_infinity` applies to a concrete unbounded
oscillating sequence `x n = (-1)^n * n` and yields a valid witness.
-/
lemma subsequences_and_infinity_witness :
    ∃ x : ℕ → ℝ,
      x 0 ≠ x 1 ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ((∃ L : ℝ, Filter.Tendsto (x ∘ φ) Filter.atTop (nhds L)) ∨
          Filter.Tendsto (x ∘ φ) Filter.atTop Filter.atTop ∨
          Filter.Tendsto (x ∘ φ) Filter.atTop Filter.atBot) := by
  refine ⟨fun n => (-1 : ℝ) ^ n * (n : ℝ), ?_, subsequences_and_infinity _⟩
  norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.subsequences_and_infinity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subsequences_and_infinity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.subsequences_and_infinity_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms subsequences_and_infinity_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
