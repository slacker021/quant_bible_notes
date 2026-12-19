-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.LeastUpperBoundPrinciple

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Propositions 1–5: Bounds in the Natural Numbers and Integers
# Markdown Proof: [[Proof of the Bounds in the Natural Numbers and Integers]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

section Proposition1

/--
Establishes that every non-empty subset `E : Set ℕ` whose real image is bounded
above in `ℝ` possesses a greatest element.
-/
theorem nat_bddAbove_has_greatest
    (E : Set ℕ)
    (h_ne : E.Nonempty)
    (h_bdd : BddAbove ((Nat.cast : ℕ → ℝ) '' E)) :
    ∃ n : ℕ, IsGreatest E n := by
  -- Milestone 1: Obtain the supremum `s` of the real image of `E`.
  obtain ⟨s, hs_lub, _⟩ :=
    QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.least_upper_bound_principle
      ((Nat.cast : ℕ → ℝ) '' E) (h_ne.image _) h_bdd
  -- Milestone 2: Since `s - 1 < s`, find `n ∈ E` with `s - 1 < (n : ℝ) ≤ s`.
  have h_not_ub : s - 1 ∉ upperBounds ((Nat.cast : ℕ → ℝ) '' E) := by
    intro h_ub
    have h_le : s ≤ s - 1 := hs_lub.2 h_ub
    linarith
  simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at h_not_ub
  rcases h_not_ub with ⟨_, ⟨n, hn_E, rfl⟩, h_gt⟩
  -- Milestone 3: Show every `m ∈ E` satisfies `m ≤ n` by discrete spacing.
  refine ⟨n, hn_E, ?_⟩
  intro m hm_E
  by_contra h_not_le
  have h_n_lt_m : n < m := Nat.lt_of_not_le h_not_le
  have h_succ_le : n + 1 ≤ m := Nat.succ_le_of_lt h_n_lt_m
  have h_real_succ : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast h_succ_le
  have h_m_le_s : (m : ℝ) ≤ s := hs_lub.1 ⟨m, hm_E, rfl⟩
  linarith

/--
Certifies that the premises of `nat_bddAbove_has_greatest` are jointly satisfiable
by a non-trivial subset of `ℕ`.
-/
lemma nat_bddAbove_has_greatest_witness :
    ∃ E : Set ℕ, E.Nonempty ∧ BddAbove ((Nat.cast : ℕ → ℝ) '' E) ∧ E.Nontrivial := by
  refine ⟨{1, 2}, ⟨1, by simp⟩, ⟨2, ?_⟩, ⟨1, by simp, 2, by simp, by norm_num⟩⟩
  rintro _ ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl <;> norm_num

end Proposition1

section Proposition2

/--
Establishes that the set of natural numbers is not bounded above in `ℝ`.
-/
theorem nat_not_bddAbove_real :
    ¬ BddAbove (Set.range (Nat.cast : ℕ → ℝ)) := by
  intro h_bdd
  have h_bdd_univ : BddAbove ((Nat.cast : ℕ → ℝ) '' (Set.univ : Set ℕ)) := by
    simpa [Set.image_univ] using h_bdd
  obtain ⟨n₀, hn₀⟩ := nat_bddAbove_has_greatest Set.univ ⟨0, trivial⟩ h_bdd_univ
  have h_le : n₀ + 1 ≤ n₀ := hn₀.2 trivial
  omega

end Proposition2

section Proposition3

/--
Establishes that every non-empty subset `E : Set ℤ` whose real image is bounded
above in `ℝ` possesses a greatest element.
-/
theorem int_bddAbove_has_greatest
    (E : Set ℤ)
    (h_ne : E.Nonempty)
    (h_bdd : BddAbove ((Int.cast : ℤ → ℝ) '' E)) :
    ∃ n : ℤ, IsGreatest E n := by
  obtain ⟨s, hs_lub, _⟩ :=
    QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.least_upper_bound_principle
      ((Int.cast : ℤ → ℝ) '' E) (h_ne.image _) h_bdd
  have h_not_ub : s - 1 ∉ upperBounds ((Int.cast : ℤ → ℝ) '' E) := by
    intro h_ub
    have h_le : s ≤ s - 1 := hs_lub.2 h_ub
    linarith
  simp only [upperBounds, Set.mem_ofPred_eq, not_forall, not_le] at h_not_ub
  rcases h_not_ub with ⟨_, ⟨n, hn_E, rfl⟩, h_gt⟩
  refine ⟨n, hn_E, ?_⟩
  intro m hm_E
  have h_m_le_s : (m : ℝ) ≤ s := hs_lub.1 ⟨m, hm_E, rfl⟩
  have h_real_lt : (m : ℝ) < (n : ℝ) + 1 := by linarith
  have h_int_lt : m < n + 1 := by exact_mod_cast h_real_lt
  omega

/--
Certifies that the premises of `int_bddAbove_has_greatest` are jointly satisfiable
by a non-trivial subset of `ℤ`.
-/
lemma int_bddAbove_has_greatest_witness :
    ∃ E : Set ℤ, E.Nonempty ∧ BddAbove ((Int.cast : ℤ → ℝ) '' E) ∧ E.Nontrivial := by
  refine ⟨{-1, 2}, ⟨-1, by simp⟩, ⟨2, ?_⟩, ⟨-1, by simp, 2, by simp, by norm_num⟩⟩
  rintro _ ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl <;> norm_num

end Proposition3

section Proposition4

/--
Establishes that every non-empty subset `E : Set ℤ` whose real image is bounded
below in `ℝ` possesses a least element.
-/
theorem int_bddBelow_has_least
    (E : Set ℤ)
    (h_ne : E.Nonempty)
    (h_bdd : BddBelow ((Int.cast : ℤ → ℝ) '' E)) :
    ∃ n : ℤ, IsLeast E n := by
  -- Milestone 1: Reflect `E` to `-E` and verify it is non-empty and bounded above.
  let negE : Set ℤ := Neg.neg '' E
  have h_negE_ne : negE.Nonempty := h_ne.image _
  rcases h_bdd with ⟨b, hb⟩
  have h_negE_bdd : BddAbove ((Int.cast : ℤ → ℝ) '' negE) := by
    refine ⟨-b, ?_⟩
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    have h_bx : b ≤ (x : ℝ) := hb ⟨x, hx, rfl⟩
    push_cast
    linarith
  -- Milestone 2: Apply Proposition 3 to `-E` and negate the maximum.
  obtain ⟨m, hm_mem, hm_ub⟩ := int_bddAbove_has_greatest negE h_negE_ne h_negE_bdd
  rcases hm_mem with ⟨n, hn_E, rfl⟩
  refine ⟨n, hn_E, ?_⟩
  intro x hx_E
  have h_le : -x ≤ -n := hm_ub ⟨x, hx_E, rfl⟩
  omega

/--
Certifies that the premises of `int_bddBelow_has_least` are jointly satisfiable
by a non-trivial subset of `ℤ`.
-/
lemma int_bddBelow_has_least_witness :
    ∃ E : Set ℤ, E.Nonempty ∧ BddBelow ((Int.cast : ℤ → ℝ) '' E) ∧ E.Nontrivial := by
  refine ⟨{-1, 2}, ⟨-1, by simp⟩, ⟨-1, ?_⟩, ⟨-1, by simp, 2, by simp, by norm_num⟩⟩
  rintro _ ⟨k, hk, rfl⟩
  rcases hk with rfl | rfl <;> norm_num

end Proposition4

section Proposition5

/--
Establishes that the set of integers is unbounded both above and below in `ℝ`.
-/
theorem int_unbounded_real :
    ¬ BddAbove (Set.range (Int.cast : ℤ → ℝ)) ∧
    ¬ BddBelow (Set.range (Int.cast : ℤ → ℝ)) := by
  constructor
  · intro h_bdd
    apply nat_not_bddAbove_real
    rcases h_bdd with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hM ⟨(n : ℤ), by simp⟩
  · intro h_bdd
    have h_bdd_univ : BddBelow ((Int.cast : ℤ → ℝ) '' (Set.univ : Set ℤ)) := by
      simpa [Set.image_univ] using h_bdd
    obtain ⟨k_min, hk_min⟩ := int_bddBelow_has_least Set.univ ⟨0, trivial⟩ h_bdd_univ
    have h_le : k_min ≤ k_min - 1 := hk_min.2 trivial
    omega

end Proposition5

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.nat_bddAbove_has_greatest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nat_bddAbove_has_greatest

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.nat_bddAbove_has_greatest_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nat_bddAbove_has_greatest_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.nat_not_bddAbove_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nat_not_bddAbove_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.int_bddAbove_has_greatest' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms int_bddAbove_has_greatest

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.int_bddAbove_has_greatest_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms int_bddAbove_has_greatest_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.int_bddBelow_has_least' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms int_bddBelow_has_least

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.int_bddBelow_has_least_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms int_bddBelow_has_least_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.int_unbounded_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms int_unbounded_real

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
