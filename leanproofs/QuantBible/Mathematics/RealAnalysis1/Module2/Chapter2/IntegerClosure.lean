-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.PropertiesOfNaturalNumbers

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Propositions 1–2: Algebraic Closure of the Integers
# Markdown Proof: [[Proof that Integer Operations Yield Integers]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.2.2 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas

/--
The set of integers embedded in `ℝ`, defined as `(-RealNat) ∪ {0} ∪ RealNat`.

**Reference:** V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
Chapter 2, Section 2.2.2, ISBN: `978-3-662-48790-7`.
-/
def RealInt : Set ℝ :=
  (Neg.neg '' RealNat) ∪ {(0 : ℝ)} ∪ RealNat

/--
Verifies that `RealInt` coincides with the range of the canonical integer coercion `ℤ → ℝ`.
-/
lemma realInt_eq_intCast :
    RealInt = Set.range (Int.cast : ℤ → ℝ) := by
  ext x
  constructor
  · intro hx
    rcases hx with (⟨k, hk_nat, rfl⟩ | hx_zero) | hx_nat
    · rw [realNat_eq_pos_natCast] at hk_nat
      rcases hk_nat with ⟨n, _, rfl⟩
      refine ⟨-(n : ℤ), ?_⟩
      push_cast
      rfl
    · rw [Set.mem_singleton_iff.mp hx_zero]
      exact ⟨0, by norm_num⟩
    · rw [realNat_eq_pos_natCast] at hx_nat
      rcases hx_nat with ⟨n, _, rfl⟩
      refine ⟨(n : ℤ), ?_⟩
      push_cast
      rfl
  · rintro ⟨z, rfl⟩
    cases z with
    | ofNat n =>
      cases n with
      | zero =>
        left
        right
        simp
      | succ k =>
        right
        rw [realNat_eq_pos_natCast]
        exact ⟨k + 1, Nat.succ_pos k, by simp⟩
    | negSucc k =>
      left
      left
      refine ⟨((k + 1 : ℕ) : ℝ), ?_, ?_⟩
      · rw [realNat_eq_pos_natCast]
        exact ⟨k + 1, Nat.succ_pos k, rfl⟩
      · simp [Int.negSucc_eq]

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes that for `m, b ∈ RealNat` with `b < m`, the difference `m - b` belongs to `RealNat`.
-/
private lemma realNat_sub_mem_of_lt {m b : ℝ} (hm : m ∈ RealNat) (hb : b ∈ RealNat) (h_lt : b < m) :
    m - b ∈ RealNat := by
  let T : Set ℝ := { x ∈ RealNat | m ≤ b + x }
  have h_T_sub : T ⊆ RealNat := fun _ hx => hx.1
  have hb_ge : (1 : ℝ) ≤ b := one_le_of_mem_realNat hb
  have h_m_mem : m ∈ T := ⟨hm, by linarith⟩
  obtain ⟨k, hk_least, _⟩ := realNat_well_ordering T h_T_sub ⟨m, h_m_mem⟩
  have hk_nat : k ∈ RealNat := hk_least.1.1
  have hk_ge : m ≤ b + k := hk_least.1.2
  have h_eq : b + k = m := by
    by_contra h_ne
    have h_gt : m < b + k := lt_of_le_of_ne hk_ge (Ne.symm h_ne)
    have h_b1_le : b + 1 ≤ m := realNat_add_one_le_of_lt hm hb h_lt
    have hk_ne_one : k ≠ 1 := by linarith
    have hk_pred_nat : k - 1 ∈ RealNat := realNat_sub_one_mem hk_nat hk_ne_one
    have h_bk_nat : b + k ∈ RealNat := realNat_add_mem hb hk_nat
    have h_m1_le : m + 1 ≤ b + k := realNat_add_one_le_of_lt h_bk_nat hm h_gt
    have hk_pred_mem : k - 1 ∈ T := ⟨hk_pred_nat, by linarith⟩
    have h_le : k ≤ k - 1 := hk_least.2 hk_pred_mem
    linarith
  have h_sub_eq : m - b = k := by linarith
  rw [h_sub_eq]
  exact hk_nat

/--
Establishes that the sum of a positive integer `m ∈ RealNat` and a negative integer
`-b` (`b ∈ RealNat`) belongs to `RealInt`.
-/
private lemma realInt_add_pos_neg {m b : ℝ} (hm : m ∈ RealNat) (hb : b ∈ RealNat) :
    m + (-b) ∈ RealInt := by
  rcases lt_trichotomy m b with h_lt | h_eq | h_gt
  · have h_diff : b - m ∈ RealNat := realNat_sub_mem_of_lt hb hm h_lt
    left
    left
    refine ⟨b - m, h_diff, ?_⟩
    ring
  · left
    right
    rw [Set.mem_singleton_iff]
    linarith
  · right
    have h_diff : m - b ∈ RealNat := realNat_sub_mem_of_lt hm hb h_gt
    have h_eq' : m + (-b) = m - b := by ring
    rw [h_eq']
    exact h_diff

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Proposition1

/--
Establishes closure of `RealInt` under additive inversion.
-/
theorem realInt_neg_mem
    {z : ℝ}
    (hz : z ∈ RealInt) :
    -z ∈ RealInt := by
  rcases hz with (⟨k, hk_nat, rfl⟩ | hz_zero) | hz_nat
  · right
    simpa using hk_nat
  · left
    right
    rw [Set.mem_singleton_iff.mp hz_zero]
    simp
  · left
    left
    exact ⟨z, hz_nat, rfl⟩

/--
Establishes closure of `RealInt` under addition.
-/
theorem realInt_add_mem
    {m n : ℝ}
    (hm : m ∈ RealInt)
    (hn : n ∈ RealInt) :
    m + n ∈ RealInt := by
  rcases hm with (⟨a, ha_nat, rfl⟩ | hm_zero) | hm_nat
  · rcases hn with (⟨b, hb_nat, rfl⟩ | hn_zero) | hn_nat
    · -- Both negative: `(-a) + (-b) = -(a + b) ∈ -RealNat`.
      left
      left
      refine ⟨a + b, realNat_add_mem ha_nat hb_nat, ?_⟩
      ring
    · rw [Set.mem_singleton_iff.mp hn_zero, add_zero]
      left
      left
      exact ⟨a, ha_nat, rfl⟩
    · -- Opposite signs: `(-a) + n = n + (-a)`.
      have h_comm : -a + n = n + (-a) := by ring
      rw [h_comm]
      exact realInt_add_pos_neg hn_nat ha_nat
  · rw [Set.mem_singleton_iff.mp hm_zero, zero_add]
    exact hn
  · rcases hn with (⟨b, hb_nat, rfl⟩ | hn_zero) | hn_nat
    · exact realInt_add_pos_neg hm_nat hb_nat
    · rw [Set.mem_singleton_iff.mp hn_zero, add_zero]
      exact Or.inr hm_nat
    · exact Or.inr (realNat_add_mem hm_nat hn_nat)

/--
Establishes closure of `RealInt` under subtraction.
-/
theorem realInt_sub_mem
    {m n : ℝ}
    (hm : m ∈ RealInt)
    (hn : n ∈ RealInt) :
    m - n ∈ RealInt := by
  have h_eq : m - n = m + (-n) := sub_eq_add_neg m n
  rw [h_eq]
  exact realInt_add_mem hm (realInt_neg_mem hn)

end Proposition1

section Proposition2

/--
Establishes closure of `RealInt` under multiplication.
-/
theorem realInt_mul_mem
    {m n : ℝ}
    (hm : m ∈ RealInt)
    (hn : n ∈ RealInt) :
    m * n ∈ RealInt := by
  rcases hm with (⟨a, ha_nat, rfl⟩ | hm_zero) | hm_nat
  · rcases hn with (⟨b, hb_nat, rfl⟩ | hn_zero) | hn_nat
    · -- Both negative: `(-a) * (-b) = a * b ∈ RealNat`.
      right
      have h_eq : (-a) * (-b) = a * b := by ring
      rw [h_eq]
      exact realNat_mul_mem ha_nat hb_nat
    · left
      right
      rw [Set.mem_singleton_iff.mp hn_zero, mul_zero]
      exact Set.mem_singleton 0
    · -- Opposite signs: `(-a) * n = -(a * n) ∈ -RealNat`.
      left
      left
      refine ⟨a * n, realNat_mul_mem ha_nat hn_nat, ?_⟩
      ring
  · left
    right
    rw [Set.mem_singleton_iff.mp hm_zero, zero_mul]
    exact Set.mem_singleton 0
  · rcases hn with (⟨b, hb_nat, rfl⟩ | hn_zero) | hn_nat
    · left
      left
      refine ⟨m * b, realNat_mul_mem hm_nat hb_nat, ?_⟩
      ring
    · left
      right
      rw [Set.mem_singleton_iff.mp hn_zero, mul_zero]
      exact Set.mem_singleton 0
    · exact Or.inr (realNat_mul_mem hm_nat hn_nat)

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of integer closure are jointly satisfiable by
distinct signed elements of `RealInt`.
-/
lemma realInt_closure_witness :
    ∃ m n : ℝ, m ∈ RealInt ∧ n ∈ RealInt ∧ m < 0 ∧ 0 < n := by
  refine ⟨-1, 1, ?_, Or.inr one_mem_realNat, by norm_num, by norm_num⟩
  left
  left
  exact ⟨1, one_mem_realNat, rfl⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realInt_eq_intCast' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realInt_eq_intCast

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realInt_neg_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realInt_neg_mem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realInt_add_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realInt_add_mem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realInt_sub_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realInt_sub_mem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realInt_mul_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realInt_mul_mem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realInt_closure_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realInt_closure_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
