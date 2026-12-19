-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.PrincipleOfArchimedes

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Natural Numbers, Integers, and Rational Numbers
# Target: Propositions 1–4: Corollaries of the Principle of Archimedes
# Markdown Proof: [[Proof of Archimedean Corollaries]]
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
Establishes that for every strictly positive real number `ε > 0`, there exists
a positive natural number `n` satisfying `0 < 1 / n < ε`.
-/
theorem exists_nat_inv_lt
    (ε : ℝ)
    (h_pos : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ (0 : ℝ) < (1 : ℝ) / (n : ℝ) ∧ (1 : ℝ) / (n : ℝ) < ε := by
  -- Milestone 1: Apply the Principle of Archimedes with `h = ε` and `x = 1`.
  obtain ⟨k, ⟨_, hk_hi⟩, _⟩ := principle_of_archimedes ε 1 h_pos
  -- Milestone 2: Deduce `0 < k` so `k = (n : ℤ)` for a positive natural number `n`.
  have hk_real_pos : (0 : ℝ) < (k : ℝ) := by nlinarith
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk_real_pos
  refine ⟨k.toNat, ?_, ?_, ?_⟩
  · omega
  · have h_cast : (k.toNat : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hk_pos)
    rw [h_cast]
    exact div_pos one_pos hk_real_pos
  · have h_cast : (k.toNat : ℝ) = (k : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (le_of_lt hk_pos)
    rw [h_cast, div_lt_iff₀ hk_real_pos]
    linarith

/--
Certifies that the premise of `exists_nat_inv_lt` is satisfiable.
-/
lemma exists_nat_inv_lt_witness : ∃ ε : ℝ, 0 < ε ∧ ε < 1 :=
  ⟨1 / 2, by norm_num, by norm_num⟩

end Proposition1

section Proposition2

/--
Establishes that a non-negative real number `x` strictly smaller than `1 / n`
for every positive natural number `n` must equal `0`.
-/
theorem eq_zero_of_lt_nat_inv
    (x : ℝ)
    (h_nonneg : 0 ≤ x)
    (h_lt : ∀ n : ℕ, 0 < n → x < (1 : ℝ) / (n : ℝ)) :
    x = 0 := by
  by_contra h_ne
  have hx_pos : 0 < x := lt_of_le_of_ne h_nonneg (Ne.symm h_ne)
  obtain ⟨n₀, hn₀_pos, _, hn₀_lt⟩ := exists_nat_inv_lt x hx_pos
  have hx_lt : x < (1 : ℝ) / (n₀ : ℝ) := h_lt n₀ hn₀_pos
  linarith

/--
Certifies that the premises of `eq_zero_of_lt_nat_inv` are jointly satisfiable.
-/
lemma eq_zero_of_lt_nat_inv_witness :
    ∃ x : ℝ, 0 ≤ x ∧ ∀ n : ℕ, 0 < n → x < (1 : ℝ) / (n : ℝ) := by
  refine ⟨0, le_rfl, ?_⟩
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  exact div_pos one_pos hn_pos

end Proposition2

section Proposition3

/--
Establishes the density of `ℚ` in `ℝ`: for any `a < b` in `ℝ`, there exists
a rational number `r : ℚ` strictly between `a` and `b`.
-/
theorem rat_dense_in_real
    (a b : ℝ)
    (h_lt : a < b) :
    ∃ r : ℚ, a < (r : ℝ) ∧ (r : ℝ) < b := by
  -- Milestone 1: Choose `n ∈ ℕ` with `0 < 1 / n < b - a`.
  have h_width : 0 < b - a := sub_pos.mpr h_lt
  obtain ⟨n, hn_pos, h_inv_pos, h_inv_lt⟩ := exists_nat_inv_lt (b - a) h_width
  -- Milestone 2: Apply the Principle of Archimedes with step size `1 / n` to `a`.
  obtain ⟨m, ⟨hm_lo, hm_hi⟩, _⟩ := principle_of_archimedes ((1 : ℝ) / (n : ℝ)) a h_inv_pos
  -- Milestone 3: Set `r = m / n : ℚ` and verify `a < r < b`.
  refine ⟨(m : ℚ) / (n : ℚ), ?_, ?_⟩
  · have h_cast : (((m : ℚ) / (n : ℚ) : ℚ) : ℝ) = (m : ℝ) * ((1 : ℝ) / (n : ℝ)) := by
      push_cast
      ring
    rw [h_cast]
    exact hm_hi
  · have h_cast : (((m : ℚ) / (n : ℚ) : ℚ) : ℝ) =
        ((m - 1 : ℤ) : ℝ) * ((1 : ℝ) / (n : ℝ)) + (1 : ℝ) / (n : ℝ) := by
      push_cast
      ring
    rw [h_cast]
    linarith

/--
Certifies that the premise of `rat_dense_in_real` is satisfiable by distinct reals.
-/
lemma rat_dense_in_real_witness : ∃ a b : ℝ, a < b :=
  ⟨0, 1, by norm_num⟩

end Proposition3

section Proposition4

/--
Establishes the existence and uniqueness of the integer floor decomposition:
for every `x : ℝ`, there exists a unique integer `k : ℤ` such that `k ≤ x < k + 1`,
yielding `0 ≤ x - k < 1` and `x = k + (x - k)`.
-/
theorem exists_unique_floor_decomposition
    (x : ℝ) :
    ∃! k : ℤ, (k : ℝ) ≤ x ∧ x < (k : ℝ) + 1 := by
  -- Milestone 1: Apply the Principle of Archimedes with step size `h = 1`.
  obtain ⟨m, ⟨hm_lo, hm_hi⟩, hm_uniq⟩ := principle_of_archimedes 1 x one_pos
  refine ⟨m - 1, ?_, ?_⟩
  · constructor
    · simpa using hm_lo
    · push_cast
      linarith
  · rintro k ⟨hk_lo, hk_hi⟩
    have h_eq : k + 1 = m := hm_uniq (k + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
    omega

/--
Derives the fractional-part bounds `0 ≤ x - k < 1` and identity `x = k + (x - k)`
for the integer floor `k` of `x`.
-/
theorem floor_fractional_part
    (x : ℝ)
    (k : ℤ)
    (hk_lo : (k : ℝ) ≤ x)
    (hk_hi : x < (k : ℝ) + 1) :
    0 ≤ x - (k : ℝ) ∧ x - (k : ℝ) < 1 ∧ x = (k : ℝ) + (x - (k : ℝ)) := by
  refine ⟨by linarith, by linarith, by ring⟩

end Proposition4

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.exists_nat_inv_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nat_inv_lt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.exists_nat_inv_lt_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_nat_inv_lt_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.eq_zero_of_lt_nat_inv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_lt_nat_inv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.eq_zero_of_lt_nat_inv_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_zero_of_lt_nat_inv_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.rat_dense_in_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_dense_in_real

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.rat_dense_in_real_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rat_dense_in_real_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.exists_unique_floor_decomposition' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_unique_floor_decomposition

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.floor_fractional_part' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms floor_fractional_part

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
