import Aesop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.DedekindCutEquivalence

/-!
# Audit File for:
  QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.DedekindCutEquivalence
# Markdown Proof: [[Proof of Dedekind's Cut Theorem and Complete Equivalence]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample

/--
Proves that no rational number satisfies `q ^ 2 = 2`.
-/
private lemma rat_sq_ne_two_dedekind (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h_eq
  have h_mul : q * q = 2 := by simpa [sq] using h_eq
  have h_num_den : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
  have h_sq_q : (q.num : ℚ) * (q.num : ℚ) = 2 * ((q.den : ℚ) * (q.den : ℚ)) := by
    rw [h_num_den]
    calc
      q * (q.den : ℚ) * (q * (q.den : ℚ)) = (q * q) * ((q.den : ℚ) * (q.den : ℚ)) := by ring
      _ = 2 * ((q.den : ℚ) * (q.den : ℚ)) := by rw [h_mul]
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
Demonstrates that removing the Least Upper Bound Axiom from `lub_implies_dedekind_cut`
admits the Dedekind cut `({q ∈ ℚ | q ≤ 0 ∨ q ^ 2 < 2}, {q ∈ ℚ | 0 < q ∧ 2 ≤ q ^ 2})`
in `ℚ`, which possesses no separating element in `ℚ`.
-/
lemma dedekind_cut_without_lub_counterexample :
    ∃ (X Y : Set ℚ),
      X ∪ Y = Set.univ ∧
      X ∩ Y = ∅ ∧
      X.Nonempty ∧
      Y.Nonempty ∧
      (∀ x ∈ X, ∀ y ∈ Y, x ≤ y) ∧
      ¬ (∃ c : ℚ, (∀ x ∈ X, x ≤ c) ∧ (∀ y ∈ Y, c ≤ y)) := by
  let X : Set ℚ := { q : ℚ | q ≤ 0 ∨ q ^ 2 < 2 }
  let Y : Set ℚ := { q : ℚ | 0 < q ∧ 2 ≤ q ^ 2 }
  refine ⟨X, Y, ?_, ?_, ⟨0, Or.inl le_rfl⟩, ⟨2, by norm_num, by norm_num⟩, ?_, ?_⟩
  · ext q
    simp only [Set.mem_union, Set.mem_univ, iff_true, X, Y, Set.mem_ofPred_eq]
    by_cases h1 : q ≤ 0
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : q ^ 2 < 2
      · exact Or.inl (Or.inr h2)
      · exact Or.inr ⟨not_le.mp h1, not_lt.mp h2⟩
  · ext q
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, X, Y, Set.mem_ofPred_eq]
    rintro ⟨h1 | h2, h3, h4⟩
    · linarith
    · linarith
  · rintro x (hx0 | hx2) y ⟨hy0, hy2⟩
    · linarith
    · by_contra h_gt
      have h_yx : y < x := not_le.mp h_gt
      have h_sq : y ^ 2 < x ^ 2 := by nlinarith
      linarith
  · rintro ⟨c, hc_u, hc_l⟩
    have hc_ge1 : 1 ≤ c := hc_u 1 (Or.inr (by norm_num))
    have hc_pos : 0 < c := by linarith
    have hc_sq_ne : c ^ 2 ≠ 2 := rat_sq_ne_two_dedekind c
    rcases lt_or_gt_of_ne hc_sq_ne with h_lt | h_gt
    · let q : ℚ := c + (2 - c ^ 2) / (2 * c + 1)
      have h_den_pos : 0 < 2 * c + 1 := by linarith
      have hq_gt_c : c < q := by
        have : 0 < (2 - c ^ 2) / (2 * c + 1) := div_pos (by linarith) h_den_pos
        dsimp only [q]
        linarith
      have hq_in_X : q ∈ X := by
        right
        have h_expand : q ^ 2 - 2 =
            ((2 - c ^ 2) / (2 * c + 1)) * (2 * c + (2 - c ^ 2) / (2 * c + 1)) - (2 - c ^ 2) := by
          dsimp only [q]
          ring
        have h_cancel : ((2 - c ^ 2) / (2 * c + 1)) * (2 * c + 1) = 2 - c ^ 2 :=
          div_mul_cancel₀ _ (ne_of_gt h_den_pos)
        have h_strict : 2 * c + (2 - c ^ 2) / (2 * c + 1) < 2 * c + 1 := by
          have : (2 - c ^ 2) / (2 * c + 1) < 1 := by
            rw [div_lt_iff₀ h_den_pos]
            nlinarith
          linarith
        have h_step_lt : ((2 - c ^ 2) / (2 * c + 1)) * (2 * c + (2 - c ^ 2) / (2 * c + 1)) <
            ((2 - c ^ 2) / (2 * c + 1)) * (2 * c + 1) :=
          mul_lt_mul_of_pos_left h_strict (div_pos (by linarith) h_den_pos)
        linarith
      exact not_lt_of_ge (hc_u q hq_in_X) hq_gt_c
    · let q : ℚ := (c + 2 / c) / 2
      have hq_lt_c : q < c := by
        have h1 : 2 / c < c := (div_lt_iff₀ hc_pos).mpr (by nlinarith)
        dsimp only [q]
        linarith
      have hq_pos : 0 < q := by
        have : 0 < 2 / c := div_pos (by norm_num) hc_pos
        dsimp only [q]
        linarith
      have hq_in_Y : q ∈ Y := by
        refine ⟨hq_pos, ?_⟩
        have h_nonneg : 0 ≤ (c - 2 / c) ^ 2 := sq_nonneg _
        have h_id : q ^ 2 - 2 = (c - 2 / c) ^ 2 / 4 := by
          have hc_ne : c ≠ 0 := ne_of_gt hc_pos
          dsimp only [q]
          field_simp [hc_ne]
          ring
        linarith
      exact not_lt_of_ge (hc_l q hq_in_Y) hq_lt_c

-- Audit 2: Lightweight Poison-Pill Smoke Test

example
    {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    (h_lub_axiom : ∀ S : Set F, S.Nonempty → BddAbove S → ∃ s : F, IsLUB S s)
    (X Y : Set F)
    (h_union : X ∪ Y = Set.univ)
    (h_disj : X ∩ Y = ∅)
    (hX_ne : X.Nonempty)
    (hY_ne : Y.Nonempty)
    (h_sep : ∀ x ∈ X, ∀ y ∈ Y, x ≤ y) : True := by
  have _ := h_lub_axiom
  have _ := h_union
  have _ := h_disj
  have _ := hX_ne
  have _ := hY_ne
  have _ := h_sep
  fail_if_success
    (have _ : ¬ (∃! c : F,
      (∀ x ∈ X, x ≤ c) ∧
      (∀ y ∈ Y, c ≤ y) ∧
      ((c ∈ X ∧ IsGreatest X c) ∨ (c ∈ Y ∧ IsLeast Y c))) := by aesop)
  fail_if_success
    (have _ : ¬ (∃! c : F,
      (∀ x ∈ X, x ≤ c) ∧
      (∀ y ∈ Y, c ≤ y) ∧
      ((c ∈ X ∧ IsGreatest X c) ∨ (c ∈ Y ∧ IsLeast Y c))) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks.dedekind_cut_without_lub_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dedekind_cut_without_lub_counterexample

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.Checks
