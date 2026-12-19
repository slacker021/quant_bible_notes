-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.WeierstrassMonotoneConvergence
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Lemma: Bolzano-Weierstrass Rule of Sequences
# Markdown Proof: [[Proof of the Bolzano-Weierstrass Lemma]]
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

-- Zone 3: Local Helper Definitions

/-- An index `m` is a peak of `x` if every subsequent term does not exceed `x m`. -/
def IsPeak (x : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ n : ℕ, m < n → x n ≤ x m

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Bolzano-Weierstrass Lemma for Sequences:
Every bounded sequence of real numbers possesses a convergent subsequence.
-/
theorem bolzano_weierstrass_lemma
    (x : ℕ → ℝ)
    (h_bdd_below : BddBelow (Set.range x))
    (h_bdd_above : BddAbove (Set.range x)) :
    ∃ (φ : ℕ → ℕ) (L : ℝ),
      StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds L) := by
  let P : Set ℕ := {m : ℕ | IsPeak x m}
  by_cases h_inf : P.Infinite
  · -- Case 1: Infinitely many peaks yield a nonincreasing subsequence.
    let φ : ℕ → ℕ := fun k =>
      Nat.rec (Classical.choose h_inf.nonempty)
        (fun _ m => Classical.choose (h_inf.exists_gt m)) k
    have h_mem : ∀ k : ℕ, φ k ∈ P := by
      intro k
      induction k with
      | zero => exact Classical.choose_spec h_inf.nonempty
      | succ k _ => exact (Classical.choose_spec (h_inf.exists_gt (φ k))).1
    have h_lt : ∀ k : ℕ, φ k < φ (k + 1) := by
      intro k
      exact (Classical.choose_spec (h_inf.exists_gt (φ k))).2
    have h_strict : StrictMono φ := strictMono_nat_of_lt_succ h_lt
    have h_anti : Antitone (x ∘ φ) := by
      apply antitone_nat_of_succ_le
      intro k
      exact h_mem k (φ (k + 1)) (h_lt k)
    have h_sub_bdd : BddBelow (Set.range (x ∘ φ)) := by
      rcases h_bdd_below with ⟨B, hB⟩
      refine ⟨B, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hB ⟨φ k, rfl⟩
    have h_conv : ∃ L : ℝ, Filter.Tendsto (x ∘ φ) Filter.atTop (nhds L) :=
      (weierstrass_monotone_nonincreasing (x ∘ φ) h_anti).mpr h_sub_bdd
    rcases h_conv with ⟨L, hL⟩
    exact ⟨φ, L, h_strict, hL⟩
  · -- Case 2: Finitely many peaks yield a strictly increasing subsequence.
    have h_fin : P.Finite := Set.not_infinite.mp h_inf
    rcases h_fin.bddAbove with ⟨N, hN⟩
    have h_next : ∀ n : ℕ, N < n → ∃ n' : ℕ, n < n' ∧ x n < x n' := by
      intro n hn
      have h_not_peak : ¬ IsPeak x n := by
        intro hp
        have h_le : n ≤ N := hN hp
        omega
      unfold IsPeak at h_not_peak
      push Not at h_not_peak
      exact h_not_peak
    let step : ℕ → ℕ := fun n =>
      if h : N < n then Classical.choose (h_next n h) else n + 1
    let ψ : ℕ → ℕ := fun k => Nat.rec (N + 1) (fun _ n => step n) k
    have h_gt_N : ∀ k : ℕ, N < ψ k := by
      intro k
      induction k with
      | zero => exact Nat.lt_succ_self N
      | succ k ih =>
        change N < step (ψ k)
        dsimp [step]
        rw [dite_eq_left ih]
        have h_spec := Classical.choose_spec (h_next (ψ k) ih)
        omega
    have h_step : ∀ k : ℕ, ψ k < ψ (k + 1) ∧ x (ψ k) < x (ψ (k + 1)) := by
      intro k
      change ψ k < step (ψ k) ∧ x (ψ k) < x (step (ψ k))
      dsimp [step]
      rw [dite_eq_left (h_gt_N k)]
      exact Classical.choose_spec (h_next (ψ k) (h_gt_N k))
    have h_strict : StrictMono ψ := strictMono_nat_of_lt_succ (fun k => (h_step k).1)
    have h_mono : Monotone (x ∘ ψ) := by
      apply monotone_nat_of_le_succ
      intro k
      exact le_of_lt (h_step k).2
    have h_sub_bdd : BddAbove (Set.range (x ∘ ψ)) := by
      rcases h_bdd_above with ⟨B, hB⟩
      refine ⟨B, ?_⟩
      rintro _ ⟨k, rfl⟩
      exact hB ⟨ψ k, rfl⟩
    have h_conv : ∃ L : ℝ, Filter.Tendsto (x ∘ ψ) Filter.atTop (nhds L) :=
      (weierstrass_monotone_nondecreasing (x ∘ ψ) h_mono).mpr h_sub_bdd
    rcases h_conv with ⟨L, hL⟩
    exact ⟨ψ, L, h_strict, hL⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas

/--
Certifies that the premises of `bolzano_weierstrass_lemma` are jointly satisfiable
by the non-convergent bounded oscillating sequence `x n = (-1)^n`.
-/
lemma bolzano_weierstrass_lemma_witness :
    ∃ x : ℕ → ℝ,
      BddBelow (Set.range x) ∧
      BddAbove (Set.range x) ∧
      x 0 ≠ x 1 := by
  refine ⟨fun n => (-1 : ℝ) ^ n, ?_, ?_, ?_⟩
  · refine ⟨-1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rcases Nat.even_or_odd n with h_even | h_odd
    · rw [h_even.neg_one_pow]; norm_num
    · rw [h_odd.neg_one_pow]
  · refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rcases Nat.even_or_odd n with h_even | h_odd
    · rw [h_even.neg_one_pow]
    · rw [h_odd.neg_one_pow]; norm_num
  · norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.bolzano_weierstrass_lemma' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_lemma

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.bolzano_weierstrass_lemma_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_lemma_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
