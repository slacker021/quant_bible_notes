import Aesop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IsomorphismAndCategoricity

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IsomorphismAndCategoricity
# Markdown Proof: [[Proof of Isomorphism and Categoricity in the Real Numbers]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Proves that no rational number squares to `2`.
-/
private lemma rat_sq_ne_two (q : ℚ) : q * q ≠ 2 := by
  intro h_eq
  have h_num_den : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
  have h_sq_q : (q.num : ℚ) * (q.num : ℚ) = 2 * ((q.den : ℚ) * (q.den : ℚ)) := by
    rw [h_num_den]
    calc
      q * (q.den : ℚ) * (q * (q.den : ℚ)) = (q * q) * ((q.den : ℚ) * (q.den : ℚ)) := by ring
      _ = 2 * ((q.den : ℚ) * (q.den : ℚ)) := by rw [h_eq]
  have h_sq_int : q.num * q.num = 2 * ((q.den : ℤ) * (q.den : ℤ)) := by exact_mod_cast h_sq_q
  have h_sq_nat : q.num.natAbs * q.num.natAbs = 2 * (q.den * q.den) := by
    have h1 : ((q.num.natAbs * q.num.natAbs : ℕ) : ℤ) = q.num * q.num := Int.natAbs_mul_self
    have h2 : ((2 * (q.den * q.den) : ℕ) : ℤ) = 2 * ((q.den : ℤ) * (q.den : ℤ)) := by
      push_cast
      rfl
    exact_mod_cast h1.trans (h_sq_int.trans h2.symm)
  have h_num_even : 2 ∣ q.num.natAbs := by
    by_contra h_odd
    have h_mod : q.num.natAbs % 2 = 1 := by omega
    have h_sq_mod : (q.num.natAbs * q.num.natAbs) % 2 = 1 := by
      rw [Nat.mul_mod, h_mod]
    have h_rhs_mod : (2 * (q.den * q.den)) % 2 = 0 := Nat.mul_mod_right 2 _
    omega
  obtain ⟨k, hk⟩ := h_num_even
  have h_den_sq : q.den * q.den = 2 * (k * k) := by
    rw [hk] at h_sq_nat
    linarith
  have h_den_even : 2 ∣ q.den := by
    by_contra h_odd
    have h_mod : q.den % 2 = 1 := by omega
    have h_sq_mod : (q.den * q.den) % 2 = 1 := by
      rw [Nat.mul_mod, h_mod]
    have h_rhs_mod : (2 * (k * k)) % 2 = 0 := Nat.mul_mod_right 2 _
    omega
  have h_dvd_gcd : 2 ∣ Nat.gcd q.num.natAbs q.den :=
    Nat.dvd_gcd ⟨k, hk⟩ h_den_even
  rw [q.reduced] at h_dvd_gcd
  omega

/--
Constructs a real square root of `2` via the supremum of `{ x : ℝ | x * x ≤ 2 }`.
-/
private lemma exists_real_sq_eq_two : ∃ y : ℝ, y * y = 2 := by
  let S : Set ℝ := { x : ℝ | x * x ≤ 2 }
  have hS_ne : S.Nonempty := ⟨1, by change (1 : ℝ) * 1 ≤ 2; norm_num⟩
  have hS_bdd : BddAbove S := ⟨2, fun x hx => by
    show x ≤ 2
    by_contra h_gt
    have : 2 < x := not_le.mp h_gt
    have : x * x ≤ 2 := hx
    nlinarith⟩
  let y : ℝ := sSup S
  have hy_lub : IsLUB S y := isLUB_csSup hS_ne hS_bdd
  have hy_ge1 : 1 ≤ y := hy_lub.1 (by change (1 : ℝ) * 1 ≤ 2; norm_num)
  refine ⟨y, ?_⟩
  by_contra h_ne
  rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
  · let ε : ℝ := min 1 ((2 - y * y) / (2 * y + 1))
    have h_den_pos : 0 < 2 * y + 1 := by linarith
    have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (by linarith) h_den_pos)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_le2 : ε ≤ (2 - y * y) / (2 * y + 1) := min_le_right _ _
    have h_in_S : y + ε ∈ S := by
      change (y + ε) * (y + ε) ≤ 2
      have h_mul : ε * (2 * y + 1) ≤ 2 - y * y := (le_div_iff₀ h_den_pos).mp hε_le2
      nlinarith
    have h_le : y + ε ≤ y := hy_lub.1 h_in_S
    linarith
  · let ε : ℝ := (y * y - 2) / (2 * y)
    have hε_pos : 0 < ε := div_pos (by linarith) (by linarith)
    have h_ub : y - ε ∈ upperBounds S := by
      intro x hx
      have hx2 : x * x ≤ 2 := hx
      by_contra h_x_gt
      have h_lt_x : y - ε < x := not_le.mp h_x_gt
      have h_prod : 2 * y * ε = y * y - 2 := by
        dsimp only [ε]
        have hy_ne : 2 * y ≠ 0 := by linarith
        exact mul_div_cancel₀ _ hy_ne
      have h_sq_ge : (y - ε) * (y - ε) > 2 := by nlinarith
      have h_pos_y_sub : 0 ≤ y - ε := by
        have : ε < y := by
          dsimp only [ε]
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
      nlinarith
    have h_le : y ≤ y - ε := hy_lub.2 h_ub
    linarith

/--
Demonstrates that removing completeness from `complete_ordered_field_categoricity`
admits the linearly ordered fields `ℚ` and `ℝ`, between which no field isomorphism exists
because `2` has a square root in `ℝ` but not in `ℚ`.
-/
lemma categoricity_without_completeness_counterexample :
    ¬ ∃ f : ℚ → ℝ,
      Function.Bijective f ∧
      (∀ x y : ℚ, f (x + y) = f x + f y) ∧
      (∀ x y : ℚ, f (x * y) = f x * f y) := by
  rintro ⟨f, h_bij, h_add, h_mul⟩
  have h0 : f 0 = 0 := by
    have h := h_add 0 0
    rw [add_zero] at h
    linarith
  have h1 : f 1 = 1 := by
    have h_sq : f 1 * f 1 = f 1 := by rw [← h_mul 1 1, mul_one]
    have h_ne0 : f 1 ≠ 0 := by
      intro h_eq
      rw [← h0] at h_eq
      exact one_ne_zero (h_bij.1 h_eq)
    exact mul_left_cancel₀ h_ne0 (by rw [h_sq, mul_one])
  have h2 : f 2 = 2 := by
    have h : (2 : ℚ) = 1 + 1 := by norm_num
    rw [h, h_add, h1]
    norm_num
  obtain ⟨y, hy⟩ := exists_real_sq_eq_two
  obtain ⟨q, hq⟩ := h_bij.2 y
  have h_sq : f (q * q) = f 2 := by
    rw [h_mul, hq, h2, hy]
  exact rat_sq_ne_two q (h_bij.1 h_sq)

-- Audit 2: Lightweight Poison-Pill Smoke Test

example : True := by
  fail_if_success
    (have _ : ¬ (∃! f : ℝ → ℝ,
      Function.Bijective f ∧
      (∀ x y : ℝ, f (x + y) = f x + f y) ∧
      (∀ x y : ℝ, f (x * y) = f x * f y) ∧
      (∀ x y : ℝ, x ≤ y ↔ f x ≤ f y)) := by aesop)
  fail_if_success
    (have _ : ¬ (∃! f : ℝ → ℝ,
      Function.Bijective f ∧
      (∀ x y : ℝ, f (x + y) = f x + f y) ∧
      (∀ x y : ℝ, f (x * y) = f x * f y) ∧
      (∀ x y : ℝ, x ≤ y ↔ f x ≤ f y)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.categoricity_without_completeness_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms categoricity_without_completeness_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
