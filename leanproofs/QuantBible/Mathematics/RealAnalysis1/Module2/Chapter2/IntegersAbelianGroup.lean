-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.IntegerClosure

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Propositions 1–2: Additive Abelian Group Structure and Non-Group
  Multiplication of Integers
# Markdown Proof: [[Proof of When Integers are Abelian]]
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

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

section Proposition1

/--
Constructs the additive subgroup of `ℝ` whose carrier is `RealInt`, certifying that
`(RealInt, +)` satisfies all axioms of an Abelian group inherited from `(ℝ, +)`.
-/
def realIntAddSubgroup : AddSubgroup ℝ where
  carrier := RealInt
  zero_mem' := Or.inl (Or.inr (Set.mem_singleton 0))
  add_mem' := fun hm hn => realInt_add_mem hm hn
  neg_mem' := fun hz => realInt_neg_mem hz

/--
Establishes that `(RealInt, +)` satisfies all four Abelian group axioms: closure,
associativity and commutativity, additive identity `0 ∈ RealInt`, and additive
inverses `-m ∈ RealInt`.
-/
theorem integers_add_abelian_group :
    (∀ m ∈ RealInt, ∀ n ∈ RealInt, m + n ∈ RealInt) ∧
    (∀ m ∈ RealInt, ∀ n ∈ RealInt, ∀ k ∈ RealInt, (m + n) + k = m + (n + k)) ∧
    (∀ m ∈ RealInt, ∀ n ∈ RealInt, m + n = n + m) ∧
    ((0 : ℝ) ∈ RealInt ∧ ∀ m ∈ RealInt, m + 0 = m ∧ 0 + m = m) ∧
    (∀ m ∈ RealInt, -m ∈ RealInt ∧ m + (-m) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm n hn
    exact realInt_add_mem hm hn
  · intro m _ n _ k _
    exact add_assoc m n k
  · intro m _ n _
    exact add_comm m n
  · refine ⟨Or.inl (Or.inr (Set.mem_singleton 0)), ?_⟩
    intro m _
    exact ⟨add_zero m, zero_add m⟩
  · intro m hm
    exact ⟨realInt_neg_mem hm, add_neg_cancel m⟩

/--
Verifies that the carrier of `realIntAddSubgroup` is identically `RealInt`.
-/
lemma realIntAddSubgroup_carrier : (realIntAddSubgroup : Set ℝ) = RealInt :=
  rfl

end Proposition1

section Proposition2

/--
Establishes that `0 ∈ RealInt` possesses no multiplicative inverse in `ℝ`.
-/
theorem zero_no_mul_inv :
    (0 : ℝ) ∈ RealInt ∧ ∀ x : ℝ, (0 : ℝ) * x ≠ 1 := by
  refine ⟨Or.inl (Or.inr (Set.mem_singleton 0)), ?_⟩
  intro x
  rw [zero_mul]
  norm_num

/--
Establishes that no integer `m ∈ RealInt \ {0, 1, -1}` has its multiplicative inverse
`m⁻¹` inside `RealInt`, proving that `(RealInt \ {0}, ·)` does not form a group.
-/
theorem integers_nonzero_mul_inv_not_mem
    {m : ℝ}
    (hm : m ∈ RealInt)
    (h_ne_zero : m ≠ 0)
    (h_ne_one : m ≠ 1)
    (h_ne_neg_one : m ≠ -1) :
    m⁻¹ ∉ RealInt := by
  -- Helper: no element of `RealInt` lies in `(0, 1)`.
  have h_no_open_unit : ∀ x ∈ RealInt, ¬ ((0 : ℝ) < x ∧ x < 1) := by
    intro x hx ⟨hx_pos, hx_lt⟩
    rcases hx with (⟨k, hk_nat, rfl⟩ | hx_zero) | hx_nat
    · have hk_ge : (1 : ℝ) ≤ k := one_le_of_mem_realNat hk_nat
      linarith
    · rw [Set.mem_singleton_iff.mp hx_zero] at hx_pos
      exact lt_irrefl 0 hx_pos
    · have hx_ge : (1 : ℝ) ≤ x := one_le_of_mem_realNat hx_nat
      linarith
  rcases hm with (⟨k, hk_nat, rfl⟩ | hm_zero) | hm_nat
  · -- Case 2: `m = -k` with `k ∈ RealNat` and `k ≠ 1`.
    have hk_ne_one : k ≠ 1 := by
      intro h_eq
      apply h_ne_neg_one
      rw [h_eq]
    have hk_gt_one : (1 : ℝ) < k := lt_of_le_of_ne (one_le_of_mem_realNat hk_nat) (Ne.symm hk_ne_one)
    have hk_pos : (0 : ℝ) < k := by linarith
    have hk_inv_pos : (0 : ℝ) < k⁻¹ := inv_pos.mpr hk_pos
    have hk_inv_lt : k⁻¹ < 1 := by
      have h_mul : k * k⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hk_pos)
      nlinarith
    intro h_inv_mem
    have h_neg_inv_mem : -((-k)⁻¹) ∈ RealInt := realInt_neg_mem h_inv_mem
    have h_eq : -((-k)⁻¹) = k⁻¹ := by
      rw [inv_neg, neg_neg]
    rw [h_eq] at h_neg_inv_mem
    exact h_no_open_unit k⁻¹ h_neg_inv_mem ⟨hk_inv_pos, hk_inv_lt⟩
  · exact False.elim (h_ne_zero (Set.mem_singleton_iff.mp hm_zero))
  · -- Case 1: `m ∈ RealNat` with `m ≠ 1`.
    have hm_gt_one : (1 : ℝ) < m := lt_of_le_of_ne (one_le_of_mem_realNat hm_nat) (Ne.symm h_ne_one)
    have hm_pos : (0 : ℝ) < m := by linarith
    have hm_inv_pos : (0 : ℝ) < m⁻¹ := inv_pos.mpr hm_pos
    have hm_inv_lt : m⁻¹ < 1 := by
      have h_mul : m * m⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hm_pos)
      nlinarith
    intro h_inv_mem
    exact h_no_open_unit m⁻¹ h_inv_mem ⟨hm_inv_pos, hm_inv_lt⟩

/--
Certifies that the premises of `integers_nonzero_mul_inv_not_mem` are jointly satisfiable.
-/
lemma integers_nonzero_mul_inv_not_mem_witness :
    ∃ m : ℝ, m ∈ RealInt ∧ m ≠ 0 ∧ m ≠ 1 ∧ m ≠ -1 := by
  have h2_nat : (2 : ℝ) ∈ RealNat := by
    have h_two : (1 : ℝ) + 1 = 2 := by norm_num
    rw [← h_two]
    exact add_one_mem_realNat one_mem_realNat
  exact ⟨2, Or.inr h2_nat, by norm_num, by norm_num, by norm_num⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.integers_add_abelian_group' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integers_add_abelian_group

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.realIntAddSubgroup_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realIntAddSubgroup_carrier

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.zero_no_mul_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zero_no_mul_inv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.integers_nonzero_mul_inv_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integers_nonzero_mul_inv_not_mem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.integers_nonzero_mul_inv_not_mem_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integers_nonzero_mul_inv_not_mem_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
