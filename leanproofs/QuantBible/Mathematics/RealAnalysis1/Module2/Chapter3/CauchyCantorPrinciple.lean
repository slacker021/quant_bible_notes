-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.LeastUpperBoundPrinciple

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 3 - Basic Lemmas Connected with the Completeness of the Real Numbers
# Target: Lemma: The Cauchy-Cantor Principle of Nested Intervals
# Markdown Proof: [[Proof of the Cauchy-Cantor Principle]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2.1, Lemma 1 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The sequence of nested closed intervals is indexed by `ℕ` starting at `0`, which is
  order-isomorphic to 1-indexed `ℕ`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3

open QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes monotonicity of the left endpoints of a nested sequence of intervals:
if `m ≤ k`, then `a m ≤ a k`.
-/
private lemma nested_left_mono
    (a : ℕ → ℝ)
    (h_left : ∀ n : ℕ, a n ≤ a (n + 1))
    {m k : ℕ}
    (h_le : m ≤ k) :
    a m ≤ a k := by
  induction k with
  | zero =>
      have hm : m = 0 := Nat.le_zero.mp h_le
      subst hm
      exact le_rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le h_le with rfl | h_lt
      · exact le_rfl
      · have h_mk : m ≤ k := Nat.lt_succ_iff.mp h_lt
        exact le_trans (ih h_mk) (h_left k)

/--
Establishes antitonicity of the right endpoints of a nested sequence of intervals:
if `n ≤ k`, then `b k ≤ b n`.
-/
private lemma nested_right_anti
    (b : ℕ → ℝ)
    (h_right : ∀ n : ℕ, b (n + 1) ≤ b n)
    {n k : ℕ}
    (h_le : n ≤ k) :
    b k ≤ b n := by
  induction k with
  | zero =>
      have hn : n = 0 := Nat.le_zero.mp h_le
      subst hn
      exact le_rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le h_le with rfl | h_lt
      · exact le_rfl
      · have h_nk : n ≤ k := Nat.lt_succ_iff.mp h_lt
        exact le_trans (h_right k) (ih h_nk)

/--
Establishes endpoint separation for nested closed intervals: every left endpoint
`a m` is at most every right endpoint `b n`.
-/
private lemma endpoint_separation
    (a b : ℕ → ℝ)
    (h_nonempty : ∀ n : ℕ, a n ≤ b n)
    (h_left : ∀ n : ℕ, a n ≤ a (n + 1))
    (h_right : ∀ n : ℕ, b (n + 1) ≤ b n) :
    ∀ m n : ℕ, a m ≤ b n := by
  intro m n
  let k : ℕ := max m n
  have h_mk : m ≤ k := le_max_left m n
  have h_nk : n ≤ k := le_max_right m n
  have h_am_ak : a m ≤ a k := nested_left_mono a h_left h_mk
  have h_ak_bk : a k ≤ b k := h_nonempty k
  have h_bk_bn : b k ≤ b n := nested_right_anti b h_right h_nk
  calc
    a m ≤ a k := h_am_ak
    _ ≤ b k := h_ak_bk
    _ ≤ b n := h_bk_bn

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Existence

/--
Establishes the existence part of the Cauchy-Cantor Principle of Nested Intervals:
for any sequence of nested non-empty closed intervals `[a n, b n]`, there exists
at least one real number `c` belonging to every interval in the sequence.
-/
theorem cauchy_cantor_principle
    (a b : ℕ → ℝ)
    (h_nonempty : ∀ n : ℕ, a n ≤ b n)
    (h_left : ∀ n : ℕ, a n ≤ a (n + 1))
    (h_right : ∀ n : ℕ, b (n + 1) ≤ b n) :
    (⋂ n : ℕ, Set.Icc (a n) (b n)).Nonempty := by
  -- Milestone 1: Verify endpoint separation `a m ≤ b n` for all `m, n`.
  have h_sep : ∀ m n : ℕ, a m ≤ b n :=
    endpoint_separation a b h_nonempty h_left h_right
  -- Milestone 2: Form the set `A` of all left endpoints and verify completeness hypotheses.
  let A : Set ℝ := Set.range a
  have h_A_nonempty : A.Nonempty := ⟨a 0, 0, rfl⟩
  have h_A_bdd : BddAbove A := by
    refine ⟨b 0, ?_⟩
    rintro x ⟨m, rfl⟩
    exact h_sep m 0
  -- Milestone 3: Apply the Least Upper Bound Principle to obtain the separating point `c`.
  obtain ⟨c, h_lub, _⟩ := least_upper_bound_principle A h_A_nonempty h_A_bdd
  have h_left_le : ∀ m : ℕ, a m ≤ c := by
    intro m
    exact h_lub.1 ⟨m, rfl⟩
  have h_le_right : ∀ n : ℕ, c ≤ b n := by
    intro n
    have h_bn_upper : b n ∈ upperBounds A := by
      rintro x ⟨m, rfl⟩
      exact h_sep m n
    exact h_lub.2 h_bn_upper
  -- Milestone 4: Conclude that `c` lies in every interval `[a n, b n]`.
  refine ⟨c, Set.mem_iInter.mpr ?_⟩
  intro n
  exact ⟨h_left_le n, h_le_right n⟩

end Existence

section Uniqueness

/--
Establishes the full Cauchy-Cantor Principle of Nested Intervals with vanishing
lengths: if in addition for every `ε > 0` there exists an index `n` with
`b n - a n < ε`, then the common point `c` is unique.
-/
theorem cauchy_cantor_principle_unique
    (a b : ℕ → ℝ)
    (h_nonempty : ∀ n : ℕ, a n ≤ b n)
    (h_left : ∀ n : ℕ, a n ≤ a (n + 1))
    (h_right : ∀ n : ℕ, b (n + 1) ≤ b n)
    (h_vanish : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, b n - a n < ε) :
    ∃! c : ℝ, c ∈ ⋂ n : ℕ, Set.Icc (a n) (b n) := by
  -- Milestone 1: Obtain existence from `cauchy_cantor_principle`.
  obtain ⟨c, hc⟩ := cauchy_cantor_principle a b h_nonempty h_left h_right
  refine ⟨c, hc, ?_⟩
  -- Milestone 2: Prove uniqueness by contradiction against the vanishing-length hypothesis.
  intro c' hc'
  by_contra h_ne
  have h_lt_or_gt : c' < c ∨ c < c' := lt_or_gt_of_ne h_ne
  rcases h_lt_or_gt with h_lt | h_gt
  · have h_eps_pos : 0 < c - c' := sub_pos.mpr h_lt
    obtain ⟨n, hn⟩ := h_vanish (c - c') h_eps_pos
    have hc_n : c ∈ Set.Icc (a n) (b n) := Set.mem_iInter.mp hc n
    have hc'_n : c' ∈ Set.Icc (a n) (b n) := Set.mem_iInter.mp hc' n
    have h_len : c - c' ≤ b n - a n := by linarith [hc_n.2, hc'_n.1]
    linarith
  · have h_eps_pos : 0 < c' - c := sub_pos.mpr h_gt
    obtain ⟨n, hn⟩ := h_vanish (c' - c) h_eps_pos
    have hc_n : c ∈ Set.Icc (a n) (b n) := Set.mem_iInter.mp hc n
    have hc'_n : c' ∈ Set.Icc (a n) (b n) := Set.mem_iInter.mp hc' n
    have h_len : c' - c ≤ b n - a n := by linarith [hc'_n.2, hc_n.1]
    linarith

end Uniqueness

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemmas

/--
Certifies that all premises of `cauchy_cantor_principle` are jointly satisfiable
by the strictly contracting sequence `[0, 1 / (n + 1)]`.
-/
lemma cauchy_cantor_principle_witness :
    ∃ (a b : ℕ → ℝ),
      (∀ n : ℕ, a n ≤ b n) ∧
      (∀ n : ℕ, a n ≤ a (n + 1)) ∧
      (∀ n : ℕ, b (n + 1) ≤ b n) ∧
      (∃ n : ℕ, b (n + 1) < b n) := by
  refine ⟨fun _ => 0, fun n => 1 / ((n : ℝ) + 1), ?_, ?_, ?_, ?_⟩
  · intro n
    have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact le_of_lt (one_div_pos.mpr h_pos)
  · intro _
    exact le_rfl
  · intro n
    have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_le : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    exact one_div_le_one_div_of_le h_pos h_le
  · refine ⟨0, ?_⟩
    norm_num

/--
Certifies that all premises of `cauchy_cantor_principle_unique` are jointly
satisfiable by the strictly contracting sequence `[0, 1 / (n + 1)]`.
-/
lemma cauchy_cantor_principle_unique_witness :
    ∃ (a b : ℕ → ℝ),
      (∀ n : ℕ, a n ≤ b n) ∧
      (∀ n : ℕ, a n ≤ a (n + 1)) ∧
      (∀ n : ℕ, b (n + 1) ≤ b n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ n : ℕ, b n - a n < ε) ∧
      (∃ n : ℕ, b (n + 1) < b n) := by
  refine ⟨fun _ => 0, fun n => 1 / ((n : ℝ) + 1), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact le_of_lt (one_div_pos.mpr h_pos)
  · intro _
    exact le_rfl
  · intro n
    have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_le : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) + 1 := by
      push_cast
      linarith
    exact one_div_le_one_div_of_le h_pos h_le
  · intro ε h_eps
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt h_eps
    refine ⟨n, ?_⟩
    simpa using hn
  · refine ⟨0, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.cauchy_cantor_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_cantor_principle

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.cauchy_cantor_principle_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_cantor_principle_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.cauchy_cantor_principle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_cantor_principle_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.cauchy_cantor_principle_unique_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cauchy_cantor_principle_unique_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3
