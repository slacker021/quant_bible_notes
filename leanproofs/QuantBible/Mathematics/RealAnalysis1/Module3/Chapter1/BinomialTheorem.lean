-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Limits
# Target: Theorem: Binomial Theorem
# Markdown Proof: [[Proof of the Binomial Theorem]]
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

-- Zone 3: Auxiliary Lemma (Pascal's Rule)

/--
Pascal's Rule: for natural numbers `n, k` with `1 ≤ k ≤ n`,
`choose n k + choose n (k - 1) = choose (n + 1) k`.
-/
lemma pascal_rule (n k : ℕ) (hk₁ : 1 ≤ k) (_hk₂ : k ≤ n) :
    Nat.choose n k + Nat.choose n (k - 1) = Nat.choose (n + 1) k := by
  cases k with
  | zero => exact absurd hk₁ (by omega)
  | succ j =>
    simpa [Nat.add_comm] using (Nat.choose_succ_succ n j).symm

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
The Binomial Theorem: for arbitrary real numbers `x, y : ℝ` and any `n : ℕ`,
`(x + y) ^ n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * x ^ (n - k) * y ^ k`.
-/
theorem binomial_theorem (x y : ℝ) (n : ℕ) :
    (x + y) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * x ^ (n - k) * y ^ k := by
  induction n with
  | zero =>
    -- Base Step (n = 0): (x + y)^0 = 1 and choose 0 0 * x^0 * y^0 = 1.
    simp
  | succ m ih =>
    -- Inductive Step (m → m + 1): factor out (x + y) and apply IH.
    have h_factor :
        (x + y) ^ (m + 1) =
          (x + y) * ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ k := by
      calc
        (x + y) ^ (m + 1) = (x + y) * (x + y) ^ m := by ring
        _ = (x + y) * ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ k := by
          rw [ih]
    -- Distribute x and y across the summation.
    have h_dist :
        (x + y) * ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ k =
          (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k + 1) * y ^ k) +
          (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ (k + 1)) := by
      rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun k _ => ?_
        ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        ring
    -- Re-index and combine overlapping terms using Pascal's Rule.
    have h_first :
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k + 1) * y ^ k =
          x ^ (m + 1) +
            ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * x ^ (m - k) * y ^ (k + 1) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k + 1 ≤ m
      · rw [show m - (k + 1) + 1 = m - k by omega]
      · have h_zero : Nat.choose m (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h_zero]
    have h_second :
        ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ (k + 1) =
          (∑ k ∈ Finset.range m, (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ (k + 1)) +
            y ^ (m + 1) := by
      rw [Finset.sum_range_succ]
      simp [Nat.choose_self]
    have h_combine :
        (∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * x ^ (m - k) * y ^ (k + 1)) +
          (∑ k ∈ Finset.range m, (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ (k + 1)) =
            ∑ k ∈ Finset.range m,
              (Nat.choose (m + 1) (k + 1) : ℝ) * x ^ (m - k) * y ^ (k + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk_lt : k < m := Finset.mem_range.mp hk
      have h_pascal :
          Nat.choose m (k + 1) + Nat.choose m k = Nat.choose (m + 1) (k + 1) :=
        pascal_rule m (k + 1) (by omega) (by omega)
      have h_pascal_real :
          (Nat.choose m (k + 1) : ℝ) + (Nat.choose m k : ℝ) = (Nat.choose (m + 1) (k + 1) : ℝ) := by
        exact_mod_cast h_pascal
      calc
        (Nat.choose m (k + 1) : ℝ) * x ^ (m - k) * y ^ (k + 1) +
            (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ (k + 1)
          = ((Nat.choose m (k + 1) : ℝ) + (Nat.choose m k : ℝ)) * x ^ (m - k) * y ^ (k + 1) := by
            ring
        _ = (Nat.choose (m + 1) (k + 1) : ℝ) * x ^ (m - k) * y ^ (k + 1) := by
            rw [h_pascal_real]
    have h_rhs :
        ∑ k ∈ Finset.range (m + 2), (Nat.choose (m + 1) k : ℝ) * x ^ (m + 1 - k) * y ^ k =
          x ^ (m + 1) +
            (∑ k ∈ Finset.range m, (Nat.choose (m + 1) (k + 1) : ℝ) * x ^ (m - k) * y ^ (k + 1)) +
            y ^ (m + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero, mul_one,
        Nat.sub_self, Nat.choose_self, Nat.succ_sub_succ_eq_sub]
      ring
    calc
      (x + y) ^ (m + 1)
        = (x + y) * ∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ k :=
          h_factor
      _ = (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k + 1) * y ^ k) +
            (∑ k ∈ Finset.range (m + 1), (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ (k + 1)) :=
          h_dist
      _ = (x ^ (m + 1) +
            ∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * x ^ (m - k) * y ^ (k + 1)) +
            ((∑ k ∈ Finset.range m, (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ (k + 1)) +
              y ^ (m + 1)) := by
          rw [h_first, h_second]
      _ = x ^ (m + 1) +
            ((∑ k ∈ Finset.range m, (Nat.choose m (k + 1) : ℝ) * x ^ (m - k) * y ^ (k + 1)) +
              (∑ k ∈ Finset.range m, (Nat.choose m k : ℝ) * x ^ (m - k) * y ^ (k + 1))) +
            y ^ (m + 1) := by
          ring
      _ = x ^ (m + 1) +
            (∑ k ∈ Finset.range m, (Nat.choose (m + 1) (k + 1) : ℝ) * x ^ (m - k) * y ^ (k + 1)) +
            y ^ (m + 1) := by
          rw [h_combine]
      _ = ∑ k ∈ Finset.range (m + 2), (Nat.choose (m + 1) k : ℝ) * x ^ (m + 1 - k) * y ^ k := by
          exact h_rhs.symm

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `binomial_theorem` applies to a concrete non-trivial instance:
`x = 1, y = 2, n = 3` gives `(1 + 2)^3 = 27`.
-/
lemma binomial_theorem_witness :
    ∃ (x y : ℝ) (n : ℕ),
      x ≠ 0 ∧ y ≠ 0 ∧ n ≥ 2 ∧
      (x + y) ^ n =
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℝ) * x ^ (n - k) * y ^ k := by
  refine ⟨1, 2, 3, by norm_num, by norm_num, by norm_num, binomial_theorem 1 2 3⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.binomial_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms binomial_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.binomial_theorem_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms binomial_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
