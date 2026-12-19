import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.BolzanoWeierstrassPrinciple

/-!
# Audit File for: QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.BolzanoWeierstrassPrinciple
# Markdown Proof: [[Proof of the Bolzano-Weierstrass Principle]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexamples and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks

open Filter Topology

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexamples

/--
Demonstrates that removing the bounded-above premise from `bolzano_weierstrass_principle`
admits `Set.range (Nat.cast : ℕ → ℝ)`, which is bounded below and infinite yet possesses
no limit point in `ℝ`.
-/
lemma bolzano_weierstrass_unbounded_counterexample :
    ∃ X : Set ℝ, BddBelow X ∧ X.Infinite ∧ ¬ (∃ p : ℝ, AccPt p (𝓟 X)) := by
  let N : Set ℝ := Set.range (Nat.cast : ℕ → ℝ)
  refine ⟨N, ?_, ?_, ?_⟩
  · refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact Nat.cast_nonneg n
  · exact Set.infinite_range_of_injective Nat.cast_injective
  · rintro ⟨p, hp⟩
    rw [accPt_iff_nhds] at hp
    let k : ℤ := ⌊p⌋
    by_cases h_eq : p = (k : ℝ)
    · obtain ⟨y, ⟨hy_ball, n, rfl⟩, hy_ne⟩ := hp (Metric.ball p (1 / 2)) (Metric.ball_mem_nhds p (by norm_num))
      rw [Metric.mem_ball, Real.dist_eq, h_eq, abs_lt] at hy_ball
      have h_int_eq : (n : ℤ) = k := by
        have h1 : (k : ℝ) - 1 < (n : ℤ) := by
          push_cast
          linarith [hy_ball.1]
        have h2 : ((n : ℤ) : ℝ) < (k : ℝ) + 1 := by
          push_cast
          linarith [hy_ball.2]
        have h1' : k - 1 < (n : ℤ) := by exact_mod_cast h1
        have h2' : (n : ℤ) < k + 1 := by exact_mod_cast h2
        omega
      apply hy_ne
      rw [h_eq, ← h_int_eq]
      norm_cast
    · have hk_lt : (k : ℝ) < p := lt_of_le_of_ne (Int.floor_le p) (Ne.symm h_eq)
      have h_lt_k1 : p < (k : ℝ) + 1 := Int.lt_floor_add_one p
      let ε : ℝ := min (p - (k : ℝ)) ((k : ℝ) + 1 - p)
      have hε_pos : 0 < ε := lt_min (sub_pos.mpr hk_lt) (sub_pos.mpr h_lt_k1)
      obtain ⟨y, ⟨hy_ball, n, rfl⟩, _⟩ := hp (Metric.ball p ε) (Metric.ball_mem_nhds p hε_pos)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy_ball
      have h_low : (k : ℝ) < (n : ℤ) := by
        have : ε ≤ p - (k : ℝ) := min_le_left _ _
        push_cast
        linarith [hy_ball.1]
      have h_high : ((n : ℤ) : ℝ) < (k : ℝ) + 1 := by
        have : ε ≤ (k : ℝ) + 1 - p := min_le_right _ _
        push_cast
        linarith [hy_ball.2]
      have h_low' : k < (n : ℤ) := by exact_mod_cast h_low
      have h_high' : (n : ℤ) < k + 1 := by exact_mod_cast h_high
      omega

/--
Demonstrates that removing the infiniteness premise from `bolzano_weierstrass_principle`
admits the non-empty singleton `{0}`, which is bounded below and above yet possesses
no limit point in `ℝ`.
-/
lemma bolzano_weierstrass_finite_counterexample :
    ∃ X : Set ℝ, BddBelow X ∧ BddAbove X ∧ X.Nonempty ∧ ¬ (∃ p : ℝ, AccPt p (𝓟 X)) := by
  refine ⟨({0} : Set ℝ), bddBelow_singleton, bddAbove_singleton, ⟨0, rfl⟩, ?_⟩
  rintro ⟨p, hp⟩
  rw [accPt_iff_nhds] at hp
  by_cases hp0 : p = 0
  · obtain ⟨y, ⟨_, hy_mem⟩, hy_ne⟩ := hp Set.univ Filter.univ_mem
    have hy0 : y = 0 := hy_mem
    exact hy_ne (hy0.trans hp0.symm)
  · have h_compl_nhds : ({0} : Set ℝ)ᶜ ∈ 𝓝 p := isClosed_singleton.isOpen_compl.mem_nhds hp0
    obtain ⟨y, ⟨hy_compl, hy_mem⟩, _⟩ := hp ({0} : Set ℝ)ᶜ h_compl_nhds
    exact hy_compl hy_mem

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    (X : Set ℝ)
    (h_bdd_below : BddBelow X)
    (h_bdd_above : BddAbove X)
    (h_inf : X.Infinite) : True := by
  have _ := h_bdd_below
  have _ := h_bdd_above
  have _ := h_inf
  fail_if_success (have _ : ¬ (∃ p : ℝ, AccPt p (𝓟 X)) := by aesop)
  fail_if_success (have _ : ¬ (∃ p : ℝ, AccPt p (𝓟 X)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexamples

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.bolzano_weierstrass_unbounded_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_unbounded_counterexample

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks.bolzano_weierstrass_finite_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_weierstrass_finite_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.Checks
