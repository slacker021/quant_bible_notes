-- Zone 1: Targeted Imports (Granular Mathlib modules only)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 4 (Continuity)
# Chapter: Chapter 2 — Uniform Continuity
# Target: Theorem: Preservation of Cauchy Sequences Under Uniform Continuity
# Markdown Proof: [[Proof of Preservation of Cauchy Sequences Under Uniform Continuity]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Chapter 4
  (ISBN: 978-0070542358).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that a uniformly continuous real-valued function maps every Cauchy
sequence in its domain to a Cauchy sequence in `ℝ`.
-/
theorem preservation_cauchy_uniform_continuity
    (E : Set ℝ)
    (f : ℝ → ℝ)
    (x : ℕ → ℝ)
    (h_uc : ∀ ε > 0, ∃ δ > 0, ∀ x' ∈ E, ∀ x'' ∈ E, |x' - x''| < δ → |f x' - f x''| < ε)
    (h_mem : ∀ n, x n ∈ E)
    (h_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → |x m - x n| < ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → |f (x m) - f (x n)| < ε := by
  intro ε hε
  -- Milestone 1: Extract a uniform modulus `δ > 0` corresponding to tolerance `ε`.
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := h_uc ε hε
  -- Milestone 2: Apply the Cauchy criterion for `x` at the positive tolerance `δ`.
  obtain ⟨N₀, hN₀⟩ := h_cauchy δ hδ_pos
  refine ⟨N₀, ?_⟩
  intro m n hm hn
  -- Milestone 3: Confirm domain membership and apply uniform continuity to `x m` and `x n`.
  have h_xm : x m ∈ E := h_mem m
  have h_xn : x n ∈ E := h_mem n
  have h_dist : |x m - x n| < δ := hN₀ m n hm hn
  exact hδ_bound (x m) h_xm (x n) h_xn h_dist

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `preservation_cauchy_uniform_continuity` are jointly
satisfiable by a non-constant uniformly continuous function `f(t) = 2 * t` on the
non-empty interval `[0, 1]` and a non-constant Cauchy sequence `x(n) = 1 / (n + 1)`.
-/
lemma preservation_cauchy_uniform_continuity_witness :
    ∃ (E : Set ℝ) (f : ℝ → ℝ) (x : ℕ → ℝ),
      (∀ ε > 0, ∃ δ > 0, ∀ x' ∈ E, ∀ x'' ∈ E, |x' - x''| < δ → |f x' - f x''| < ε) ∧
      (∀ n, x n ∈ E) ∧
      (∀ ε > 0, ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → |x m - x n| < ε) ∧
      E.Nonempty ∧
      (∃ t₁ ∈ E, ∃ t₂ ∈ E, f t₁ ≠ f t₂) ∧
      (∃ m n, x m ≠ x n) := by
  refine ⟨Set.Icc (0 : ℝ) 1, fun t => 2 * t, fun n => 1 / ((n : ℝ) + 1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Uniform continuity of `f(t) = 2 * t` with `δ = ε / 2`.
    intro ε hε
    refine ⟨ε / 2, by linarith, ?_⟩
    intro x' _ x'' _ h_dist
    have h_factor : |2 * x' - 2 * x''| = 2 * |x' - x''| := by
      calc
        |2 * x' - 2 * x''| = |2 * (x' - x'')| := by ring_nf
        _ = |2| * |x' - x''| := abs_mul 2 (x' - x'')
        _ = 2 * |x' - x''| := by norm_num
    calc
      |2 * x' - 2 * x''| = 2 * |x' - x''| := h_factor
      _ < 2 * (ε / 2) := by linarith
      _ = ε := by ring
  · -- Domain membership: `0 ≤ 1 / (n + 1) ≤ 1` for every `n : ℕ`.
    intro n
    have h_den_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h_den_ge : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    constructor
    · positivity
    · exact (div_le_one h_den_pos).mpr h_den_ge
  · -- Cauchy property of `x(n) = 1 / (n + 1)`.
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, ?_⟩
    intro m n hm hn
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hm_ge : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith
    have hn_ge : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have h_xm_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos hm_ge
    have h_xn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos hn_ge
    have h_bound : 2 / ((N : ℝ) + 1) < ε := by
      have h_mul : 2 < ε * (N : ℝ) := by
        have h := (div_lt_iff₀ hε).mp hN
        linarith
      rw [div_lt_iff₀ hN_pos]
      linarith
    calc
      |1 / ((m : ℝ) + 1) - 1 / ((n : ℝ) + 1)|
          ≤ |1 / ((m : ℝ) + 1)| + |1 / ((n : ℝ) + 1)| := abs_sub _ _
      _ = 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
          rw [abs_of_pos (one_div_pos.mpr hm_pos), abs_of_pos (one_div_pos.mpr hn_pos)]
      _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by linarith
      _ = 2 / ((N : ℝ) + 1) := by ring
      _ < ε := h_bound
  · -- Non-emptiness of `E = [0, 1]`.
    exact ⟨0, by norm_num, by norm_num⟩
  · -- Non-degeneracy of `f`.
    refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num
  · -- Non-degeneracy of `x`.
    refine ⟨0, 1, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.preservation_cauchy_uniform_continuity' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms preservation_cauchy_uniform_continuity

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.preservation_cauchy_uniform_continuity_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms preservation_cauchy_uniform_continuity_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
