-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.BoundsInNaturalsAndIntegers

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Theorem: The Principle of Archimedes
# Markdown Proof: [[Proof of the Principle of Archimedes]]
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

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes the Principle of Archimedes: for any strictly positive step size `h > 0`
and any real number `x`, there exists a unique integer `k : ℤ` such that
`(k - 1) * h ≤ x < k * h`.
-/
theorem principle_of_archimedes
    (h x : ℝ)
    (h_pos : 0 < h) :
    ∃! k : ℤ, ((k - 1 : ℤ) : ℝ) * h ≤ x ∧ x < (k : ℝ) * h := by
  -- Milestone 1: Define `E = { n : ℤ | x / h < n }` and show `E` is non-empty and bounded below.
  let E : Set ℤ := { n : ℤ | x / h < (n : ℝ) }
  have h_E_ne : E.Nonempty := by
    have h_not_ub : ¬ BddAbove (Set.range (Int.cast : ℤ → ℝ)) := int_unbounded_real.1
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    apply h_not_ub
    refine ⟨x / h, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_contra h_gt
    push Not at h_gt
    have hn_E : n ∈ E := h_gt
    rw [h_empty] at hn_E
    exact hn_E
  have h_E_bdd : BddBelow ((Int.cast : ℤ → ℝ) '' E) := by
    refine ⟨x / h, ?_⟩
    rintro _ ⟨n, hn_E, rfl⟩
    exact le_of_lt hn_E
  -- Milestone 2: Extract `k = min E` via `int_bddBelow_has_least` and derive `(k - 1) ≤ x / h < k`.
  obtain ⟨k, hk_E, hk_lb⟩ := int_bddBelow_has_least E h_E_ne h_E_bdd
  have h_lt_k : x / h < (k : ℝ) := hk_E
  have h_pred_le : ((k - 1 : ℤ) : ℝ) ≤ x / h := by
    by_contra h_gt
    push Not at h_gt
    have h_pred_E : k - 1 ∈ E := h_gt
    have h_le : k ≤ k - 1 := hk_lb h_pred_E
    omega
  -- Milestone 3: Multiply across by `h > 0` to recover `(k - 1) * h ≤ x < k * h`.
  have h_bracket : ((k - 1 : ℤ) : ℝ) * h ≤ x ∧ x < (k : ℝ) * h := by
    constructor
    · have h_mul := mul_le_mul_of_nonneg_right h_pred_le (le_of_lt h_pos)
      rwa [div_mul_cancel₀ x (ne_of_gt h_pos)] at h_mul
    · have h_mul := mul_lt_mul_of_pos_right h_lt_k h_pos
      rwa [div_mul_cancel₀ x (ne_of_gt h_pos)] at h_mul
  -- Milestone 4: Establish uniqueness of `k`.
  refine ⟨k, h_bracket, ?_⟩
  rintro k' ⟨hk'_lo, hk'_hi⟩
  by_contra h_ne
  rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
  · have h_le : k' ≤ k - 1 := by omega
    have h_real_le : (k' : ℝ) ≤ ((k - 1 : ℤ) : ℝ) := by exact_mod_cast h_le
    have h_mul : (k' : ℝ) * h ≤ ((k - 1 : ℤ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right h_real_le (le_of_lt h_pos)
    linarith [h_bracket.1]
  · have h_le : k ≤ k' - 1 := by omega
    have h_real_le : (k : ℝ) ≤ ((k' - 1 : ℤ) : ℝ) := by exact_mod_cast h_le
    have h_mul : (k : ℝ) * h ≤ ((k' - 1 : ℤ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right h_real_le (le_of_lt h_pos)
    linarith [h_bracket.2]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `principle_of_archimedes` are jointly satisfiable
by a non-unit step size and non-integer target.
-/
lemma principle_of_archimedes_witness :
    ∃ h x : ℝ, 0 < h ∧ h ≠ 1 ∧ x ≠ 0 := by
  exact ⟨1 / 2, 3 / 4, by norm_num, by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.principle_of_archimedes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms principle_of_archimedes

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.principle_of_archimedes_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms principle_of_archimedes_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
