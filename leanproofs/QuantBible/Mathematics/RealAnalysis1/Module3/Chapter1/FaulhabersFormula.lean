-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.BinomialTheorem

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Limits
# Target: Theorem: Faulhaber's Formula
# Markdown Proof: [[Derivation of Faulhaber's Formulae]]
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

-- Zone 3: Definition and Auxiliary Lemmas

/--
The sum of the `k`-th powers of the first `n` positive integers:
`S_k(n) := ∑_{i=1}^n i^k`.
-/
def powerSum (k n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 n, (i : ℝ) ^ k

/--
Telescoping identity for consecutive `(k + 1)`-st powers:
`∑_{x=1}^n ((x + 1)^{k+1} - x^{k+1}) = (n + 1)^{k+1} - 1`.
-/
lemma telescoping_power_sum (k n : ℕ) :
    ∑ x ∈ Finset.Icc 1 n, (((x : ℝ) + 1) ^ (k + 1) - (x : ℝ) ^ (k + 1)) =
      ((n : ℝ) + 1) ^ (k + 1) - 1 := by
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    push_cast
    ring

/--
Pascal's identity for power sums:
`(n + 1)^{k+1} - 1 = ∑_{j=0}^k choose (k + 1) j * S_j(n)`.
-/
lemma pascal_power_sum_identity (k n : ℕ) :
    ((n : ℝ) + 1) ^ (k + 1) - 1 =
      ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 1) j : ℝ) * powerSum j n := by
  rw [← telescoping_power_sum k n]
  have h_term :
      ∀ x : ℝ,
        (x + 1) ^ (k + 1) - x ^ (k + 1) =
          ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 1) j : ℝ) * x ^ j := by
    intro x
    have h_bin := binomial_theorem 1 x (k + 1)
    rw [add_comm 1 x] at h_bin
    rw [h_bin, Finset.sum_range_succ]
    simp only [Nat.choose_self, Nat.cast_one, one_pow, one_mul, mul_one]
    ring
  calc
    ∑ x ∈ Finset.Icc 1 n, (((x : ℝ) + 1) ^ (k + 1) - (x : ℝ) ^ (k + 1))
      = ∑ x ∈ Finset.Icc 1 n,
          ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 1) j : ℝ) * (x : ℝ) ^ j := by
        refine Finset.sum_congr rfl fun x _ => h_term (x : ℝ)
    _ = ∑ j ∈ Finset.range (k + 1),
          ∑ x ∈ Finset.Icc 1 n, (Nat.choose (k + 1) j : ℝ) * (x : ℝ) ^ j := by
        rw [Finset.sum_comm]
    _ = ∑ j ∈ Finset.range (k + 1), (Nat.choose (k + 1) j : ℝ) * powerSum j n := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [powerSum, Finset.mul_sum]

/--
Recursive formula for power sums:
`S_k(n) = (1 / (k + 1)) * ((n + 1)^{k+1} - 1 - ∑_{j=0}^{k-1} choose (k + 1) j * S_j(n))`.
-/
lemma powerSum_recursive (k n : ℕ) :
    powerSum k n =
      (1 / ((k : ℝ) + 1)) *
        (((n : ℝ) + 1) ^ (k + 1) - 1 -
          ∑ j ∈ Finset.range k, (Nat.choose (k + 1) j : ℝ) * powerSum j n) := by
  have h_id := pascal_power_sum_identity k n
  rw [Finset.sum_range_succ] at h_id
  have h_choose : Nat.choose (k + 1) k = k + 1 := by
    rw [Nat.choose_succ_self_right]
  rw [h_choose] at h_id
  push_cast at h_id
  have h_pos : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [h_pos]
  linarith

-- Zone 5: Primary Target Theorem

/--
Faulhaber's Formula: for every `k : ℕ`, there exists a polynomial `P : Polynomial ℝ`
of degree `k + 1` with leading coefficient `1 / (k + 1)` and `P(0) = 0` such that
`P(n) = ∑_{i=1}^n i^k` for all `n : ℕ`.
-/
theorem faulhabers_formula (k : ℕ) :
    ∃ P : Polynomial ℝ,
      P.natDegree = k + 1 ∧
      P.leadingCoeff = 1 / ((k : ℝ) + 1) ∧
      P.eval 0 = 0 ∧
      ∀ n : ℕ, P.eval (n : ℝ) = powerSum k n := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k = 0
    · subst hk
      refine ⟨Polynomial.X, Polynomial.natDegree_X, ?_, Polynomial.eval_X, ?_⟩
      · simp
      · intro n
        simp [powerSum]
    · -- Inductive step: k ≥ 1
      let Q : ℕ → Polynomial ℝ := fun j =>
        if hj : j < k then Classical.choose (ih j hj) else 0
      have hQ :
          ∀ j, ∀ (hj : j < k),
            (Q j).natDegree = j + 1 ∧
            (Q j).leadingCoeff = 1 / ((j : ℝ) + 1) ∧
            (Q j).eval 0 = 0 ∧
            ∀ n : ℕ, (Q j).eval (n : ℝ) = powerSum j n := by
        intro j hj
        dsimp [Q]
        rw [dite_eq_left hj]
        exact Classical.choose_spec (ih j hj)
      let R : Polynomial ℝ :=
        ∑ j ∈ Finset.range k, Polynomial.C (Nat.choose (k + 1) j : ℝ) * Q j
      let A : Polynomial ℝ := (Polynomial.X + 1) ^ (k + 1)
      let B : Polynomial ℝ := 1 + R
      let P : Polynomial ℝ := Polynomial.C (1 / ((k : ℝ) + 1)) * (A - B)
      have hA_monic : A.Monic := by
        dsimp [A]
        exact (Polynomial.monic_X_add_C 1).pow (k + 1)
      have hA_deg : A.natDegree = k + 1 := by
        dsimp [A]
        rw [Polynomial.natDegree_pow, show (1 : Polynomial ℝ) = Polynomial.C 1 by simp,
          Polynomial.natDegree_X_add_C, mul_one]
      have hR_deg : R.natDegree < k + 1 := by
        have hR_le : R.natDegree ≤ k := by
          dsimp [R]
          have h_sum_le :
              ∀ s : Finset ℕ, (∀ j ∈ s, j < k) →
                (∑ j ∈ s, Polynomial.C (Nat.choose (k + 1) j : ℝ) * Q j).natDegree ≤ k := by
            intro s hs
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a t ha iht =>
              rw [Finset.sum_insert ha]
              refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (iht fun j hj => hs j (Finset.mem_insert_of_mem hj)))
              have ha_lt : a < k := hs a (Finset.mem_insert_self a t)
              calc
                (Polynomial.C (Nat.choose (k + 1) a : ℝ) * Q a).natDegree
                  ≤ (Polynomial.C (Nat.choose (k + 1) a : ℝ)).natDegree + (Q a).natDegree :=
                    Polynomial.natDegree_mul_le
                _ = 0 + (a + 1) := by
                    rw [Polynomial.natDegree_C, (hQ a ha_lt).1]
                _ ≤ k := by omega
          exact h_sum_le (Finset.range k) fun j hj => Finset.mem_range.mp hj
        omega
      have hB_deg : B.natDegree < A.natDegree := by
        rw [hA_deg]
        dsimp [B]
        calc
          (1 + R).natDegree ≤ max (1 : Polynomial ℝ).natDegree R.natDegree :=
            Polynomial.natDegree_add_le 1 R
          _ < k + 1 := by
            simp only [Polynomial.natDegree_one]
            exact max_lt (by omega) hR_deg
      have hAB_deg : (A - B).natDegree = k + 1 := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hB_deg, hA_deg]
      have hAB_lc : (A - B).leadingCoeff = 1 := by
        rw [Polynomial.leadingCoeff, hAB_deg, Polynomial.coeff_sub,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : B.natDegree < k + 1), sub_zero,
          ← hA_deg, ← Polynomial.leadingCoeff, hA_monic.leadingCoeff]
      have h_coeff_ne : (1 / ((k : ℝ) + 1)) ≠ 0 := by positivity
      refine ⟨P, ?_, ?_, ?_, ?_⟩
      · dsimp [P]
        rw [Polynomial.natDegree_C_mul h_coeff_ne, hAB_deg]
      · dsimp [P]
        rw [Polynomial.leadingCoeff, Polynomial.natDegree_C_mul h_coeff_ne,
          Polynomial.coeff_C_mul, ← Polynomial.leadingCoeff, hAB_lc, mul_one]
      · dsimp [P, A, B, R]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
          zero_add, one_pow]
        have h_eval_R :
            Polynomial.eval 0 (∑ j ∈ Finset.range k, Polynomial.C (Nat.choose (k + 1) j : ℝ) * Q j) =
              ∑ j ∈ Finset.range k, (Nat.choose (k + 1) j : ℝ) * (Q j).eval 0 := by
          change Polynomial.evalRingHom 0 _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [h_eval_R]
        have h_sum_zero :
            ∑ j ∈ Finset.range k, (Nat.choose (k + 1) j : ℝ) * (Q j).eval 0 = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          rw [(hQ j (Finset.mem_range.mp hj)).2.2.1, mul_zero]
        rw [h_sum_zero, add_zero, sub_self, mul_zero]
      · intro n
        rw [powerSum_recursive k n]
        dsimp [P, A, B, R]
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have h_eval_R :
            Polynomial.eval (n : ℝ) (∑ j ∈ Finset.range k, Polynomial.C (Nat.choose (k + 1) j : ℝ) * Q j) =
              ∑ j ∈ Finset.range k, (Nat.choose (k + 1) j : ℝ) * (Q j).eval (n : ℝ) := by
          change Polynomial.evalRingHom (n : ℝ) _ = _
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => by simp
        rw [h_eval_R]
        have h_sum_eq :
            ∑ j ∈ Finset.range k, (Nat.choose (k + 1) j : ℝ) * (Q j).eval (n : ℝ) =
              ∑ j ∈ Finset.range k, (Nat.choose (k + 1) j : ℝ) * powerSum j n := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [(hQ j (Finset.mem_range.mp hj)).2.2.2 n]
        rw [h_sum_eq]
        ring

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that `faulhabers_formula` applies to a concrete non-trivial instance:
`k = 2` yields a cubic polynomial with leading coefficient `1 / 3`.
-/
lemma faulhabers_formula_witness :
    ∃ (k : ℕ) (P : Polynomial ℝ),
      k ≥ 2 ∧
      P.natDegree = k + 1 ∧
      P.leadingCoeff = 1 / ((k : ℝ) + 1) ∧
      P.eval 0 = 0 ∧
      ∀ n : ℕ, P.eval (n : ℝ) = powerSum k n := by
  obtain ⟨P, hdeg, hlc, h0, heval⟩ := faulhabers_formula 2
  exact ⟨2, P, by norm_num, hdeg, hlc, h0, heval⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.faulhabers_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms faulhabers_formula

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.faulhabers_formula_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms faulhabers_formula_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
