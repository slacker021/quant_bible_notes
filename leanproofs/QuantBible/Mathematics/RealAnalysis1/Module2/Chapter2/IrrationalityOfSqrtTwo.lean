-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.LeastUpperBoundPrinciple
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.EuclidsLemma

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Propositions 1–2: Existence, Uniqueness, and Irrationality of √2
# Markdown Proof: [[Proof that the Square Root of 2 is Irrational]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2.3 (ISBN 978-3-662-48790-7)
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
Establishes that there exists a unique strictly positive real number `s`
satisfying `s ^ 2 = 2`, constructed via the Least Upper Bound Principle.
-/
theorem exists_unique_pos_sqrt_two :
    ∃! s : ℝ, 0 < s ∧ s ^ 2 = 2 := by
  let X : Set ℝ := { x : ℝ | 0 < x ∧ x ^ 2 < 2 }
  let Y : Set ℝ := { y : ℝ | 0 < y ∧ 2 < y ^ 2 }
  -- Milestone 1: Verify `1 ∈ X` and `2 ∈ Y`, and that `X` is bounded above by `2`.
  have h1_X : (1 : ℝ) ∈ X := ⟨by norm_num, by norm_num⟩
  have h2_Y : (2 : ℝ) ∈ Y := ⟨by norm_num, by norm_num⟩
  have h_X_le_Y : ∀ x ∈ X, ∀ y ∈ Y, x ≤ y := by
    intro x hx y hy
    have h_sq : x ^ 2 < y ^ 2 := lt_trans hx.2 hy.2
    nlinarith [hx.1, hy.1]
  have h_bdd : BddAbove X := ⟨2, fun x hx => h_X_le_Y x hx 2 h2_Y⟩
  -- Milestone 2: Obtain the supremum `s` via the Least Upper Bound Principle.
  obtain ⟨s, hs_lub, _⟩ :=
    QuantBible.Mathematics.RealAnalysis1.Module2.Chapter1.least_upper_bound_principle
      X ⟨1, h1_X⟩ h_bdd
  have h1_le_s : (1 : ℝ) ≤ s := hs_lub.1 h1_X
  have hs_le_2 : s ≤ 2 := hs_lub.2 (fun x hx => h_X_le_Y x hx 2 h2_Y)
  have hs_pos : (0 : ℝ) < s := by linarith
  have h_s_le_Y : ∀ y ∈ Y, s ≤ y := fun y hy => hs_lub.2 (fun x hx => h_X_le_Y x hx y hy)
  -- Milestone 3: Rule out `s ^ 2 < 2` and `2 < s ^ 2` via the `Δ / (3 * s)` perturbation.
  have hs_sq : s ^ 2 = 2 := by
    rcases lt_trichotomy (s ^ 2) 2 with h_lt | h_eq | h_gt
    · exfalso
      let Δ : ℝ := 2 - s ^ 2
      have hΔ_pos : 0 < Δ := by linarith
      have hΔ_le_one : Δ ≤ 1 := by nlinarith
      have h3s_pos : 0 < 3 * s := by linarith
      have h_step_pos : 0 < Δ / (3 * s) := div_pos hΔ_pos h3s_pos
      have h_step_lt_one : Δ / (3 * s) < 1 := by
        rw [div_lt_one h3s_pos]
        linarith
      have h_step_le : Δ / (3 * s) ≤ Δ / 3 := by
        have h_inv : 1 / (3 * s) ≤ 1 / 3 := by
          rw [one_div_le_one_div h3s_pos (by norm_num)]
          linarith
        calc
          Δ / (3 * s) = Δ * (1 / (3 * s)) := by ring
          _ ≤ Δ * (1 / 3) := mul_le_mul_of_nonneg_left h_inv (le_of_lt hΔ_pos)
          _ = Δ / 3 := by ring
      have h_sq_lt : (s + Δ / (3 * s)) ^ 2 < 2 := by
        have h_expand :
            (s + Δ / (3 * s)) ^ 2 = s ^ 2 + 2 * Δ / 3 + (Δ / (3 * s)) ^ 2 := by
          field_simp [ne_of_gt hs_pos]
          ring
        have h_sq_step : (Δ / (3 * s)) ^ 2 < Δ / (3 * s) := by nlinarith
        linarith
      have h_mem_X : s + Δ / (3 * s) ∈ X := ⟨by linarith, h_sq_lt⟩
      have h_le : s + Δ / (3 * s) ≤ s := hs_lub.1 h_mem_X
      linarith
    · exact h_eq
    · exfalso
      let Δ : ℝ := s ^ 2 - 2
      have hΔ_pos : 0 < Δ := by linarith
      have h3s_pos : 0 < 3 * s := by linarith
      have h_step_pos : 0 < Δ / (3 * s) := div_pos hΔ_pos h3s_pos
      have h_step_lt_s : Δ / (3 * s) < s := by
        rw [div_lt_iff₀ h3s_pos]
        nlinarith
      have h_sq_gt : 2 < (s - Δ / (3 * s)) ^ 2 := by
        have h_expand :
            (s - Δ / (3 * s)) ^ 2 = s ^ 2 - 2 * Δ / 3 + (Δ / (3 * s)) ^ 2 := by
          field_simp [ne_of_gt hs_pos]
          ring
        have h_sq_nonneg : 0 ≤ (Δ / (3 * s)) ^ 2 := sq_nonneg _
        linarith
      have h_mem_Y : s - Δ / (3 * s) ∈ Y := ⟨by linarith, h_sq_gt⟩
      have h_le : s ≤ s - Δ / (3 * s) := h_s_le_Y _ h_mem_Y
      linarith
  -- Milestone 4: Establish uniqueness among strictly positive real numbers.
  refine ⟨s, ⟨hs_pos, hs_sq⟩, ?_⟩
  rintro s' ⟨hs'_pos, hs'_sq⟩
  nlinarith

end Proposition1

section Proposition2

/--
Establishes that `√2` is irrational (`Real.sqrt 2 ∉ Set.range ((↑) : ℚ → ℝ)`),
via Euclid's Lemma applied to a reduced rational representation.
-/
theorem sqrt_two_irrational : Irrational (Real.sqrt 2) := by
  -- Show `Real.sqrt 2 ∉ Set.range ((↑) : ℚ → ℝ)`.
  rintro ⟨q, hq⟩
  -- Milestone 1: Extract the reduced numerator `m = q.num` and positive denominator `n = q.den`.
  have h_sq : ((q : ℝ)) ^ 2 = 2 := by
    rw [hq]
    exact Real.sq_sqrt (by norm_num)
  have h_den_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  have h_q_cast : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
  have h_real_eq : (q.num : ℝ) ^ 2 = 2 * (q.den : ℝ) ^ 2 := by
    rw [h_q_cast, div_pow] at h_sq
    have h_den_sq_ne : (q.den : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 h_den_ne
    have h_mul := congrArg (fun t => t * (q.den : ℝ) ^ 2) h_sq
    field_simp [h_den_ne] at h_mul
    linarith
  have h_int_eq : q.num ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
    exact_mod_cast h_real_eq
  -- Milestone 2: Apply Euclid's Lemma to show `2 ∣ q.num`.
  have h_two_dvd_num_sq : ((2 : ℕ) : ℤ) ∣ q.num * q.num := by
    refine ⟨(q.den : ℤ) ^ 2, ?_⟩
    simpa [sq] using h_int_eq
  have h_two_dvd_num : ((2 : ℕ) : ℤ) ∣ q.num := by
    rcases euclids_lemma 2 q.num q.num Nat.prime_two h_two_dvd_num_sq with h | h <;> exact h
  -- Milestone 3: Substitute `q.num = 2 * k` and apply Euclid's Lemma to show `2 ∣ q.den`.
  obtain ⟨k, hk⟩ := h_two_dvd_num
  have h_den_sq : (q.den : ℤ) ^ 2 = 2 * k ^ 2 := by
    have h_sub : (2 * k) ^ 2 = 2 * (q.den : ℤ) ^ 2 := by
      have hk' : q.num = 2 * k := by simpa using hk
      rw [← hk']
      exact h_int_eq
    linarith
  have h_two_dvd_den_sq : ((2 : ℕ) : ℤ) ∣ (q.den : ℤ) * (q.den : ℤ) := by
    refine ⟨k ^ 2, ?_⟩
    simpa [sq] using h_den_sq
  have h_two_dvd_den : ((2 : ℕ) : ℤ) ∣ (q.den : ℤ) := by
    rcases euclids_lemma 2 (q.den : ℤ) (q.den : ℤ) Nat.prime_two h_two_dvd_den_sq with h | h <;>
      exact h
  -- Milestone 4: Derive contradiction with `Nat.Coprime q.num.natAbs q.den`.
  have h_two_dvd_num_abs : 2 ∣ q.num.natAbs := Int.ofNat_dvd_left.mp ⟨k, hk⟩
  have h_two_dvd_den_nat : 2 ∣ q.den := Int.ofNat_dvd.mp h_two_dvd_den
  have h_two_dvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd h_two_dvd_num_abs h_two_dvd_den_nat
  have h_gcd_one : Nat.gcd q.num.natAbs q.den = 1 := q.reduced
  rw [h_gcd_one] at h_two_dvd_gcd
  exact Nat.prime_two.not_dvd_one h_two_dvd_gcd

end Proposition2

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.exists_unique_pos_sqrt_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_unique_pos_sqrt_two

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.sqrt_two_irrational' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_two_irrational

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
