-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Theorem: Positional Computational System (Existence and Uniqueness of Order)
# Markdown Proof: [[Proof of Positional Computational System]]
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

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes the Bernoulli-type linear lower bound `1 + n * (q - 1) ≤ q ^ n`
for every natural base `q > 1` and natural exponent `n`.
-/
private lemma base_pow_ge_linear (q : ℕ) (hq : 1 < q) (n : ℕ) :
    1 + (n : ℝ) * ((q : ℝ) - 1) ≤ (q : ℝ) ^ n := by
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h_sub_nonneg : 0 ≤ (q : ℝ) - 1 := by linarith
  induction n with
  | zero =>
    simp
  | succ k ih =>
    have h_step : (q : ℝ) ^ (k + 1) = (q : ℝ) * (q : ℝ) ^ k := by rw [pow_succ']
    have h_prod : (q : ℝ) * (1 + (k : ℝ) * ((q : ℝ) - 1)) ≤ (q : ℝ) * (q : ℝ) ^ k :=
      mul_le_mul_of_nonneg_left ih (by linarith)
    have h_quad : 0 ≤ (k : ℝ) * ((q : ℝ) - 1) ^ 2 := by positivity
    push_cast
    nlinarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes that integer exponentiation `m ↦ (q : ℝ) ^ m` is strictly monotonically
increasing on `ℤ` for every natural base `q > 1`.
-/
theorem positional_base_zpow_strict_mono
    (q : ℕ)
    (hq : 1 < q) :
    StrictMono (fun m : ℤ => (q : ℝ) ^ m) := by
  intro m n hmn
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact zpow_lt_zpow_right₀ hq_real hmn

/--
Establishes the existence and uniqueness of the integer order `p ∈ ℤ` of a strictly
positive real number `x` in any natural base `q > 1`, satisfying `q ^ p ≤ x < q ^ (p + 1)`.
-/
theorem positional_order_exists_unique
    (q : ℕ)
    (hq : 1 < q)
    (x : ℝ)
    (hx : 0 < x) :
    ∃! p : ℤ, (q : ℝ) ^ p ≤ x ∧ x < (q : ℝ) ^ (p + 1) := by
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
  have h_step_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have h_mono : StrictMono (fun m : ℤ => (q : ℝ) ^ m) := positional_base_zpow_strict_mono q hq
  -- Milestone 1: Define the predicate `P m ↔ x < q ^ m` and show it is inhabited.
  let P : ℤ → Prop := fun m => x < (q : ℝ) ^ m
  have h_nonempty : ∃ m : ℤ, P m := by
    obtain ⟨n, hn⟩ := exists_nat_gt (x / ((q : ℝ) - 1))
    refine ⟨(n : ℤ), ?_⟩
    have h1 : x < (n : ℝ) * ((q : ℝ) - 1) := (div_lt_iff₀ h_step_pos).mp hn
    have h2 : 1 + (n : ℝ) * ((q : ℝ) - 1) ≤ (q : ℝ) ^ n := base_pow_ge_linear q hq n
    have h3 : (q : ℝ) ^ (n : ℤ) = (q : ℝ) ^ n := zpow_natCast (q : ℝ) n
    dsimp only [P]
    rw [h3]
    linarith
  -- Milestone 2: Show `P` is bounded below in `ℤ` using the reciprocal `1 / x`.
  have h_bdd_below : ∃ b : ℤ, ∀ m : ℤ, P m → b ≤ m := by
    obtain ⟨M, hM⟩ := exists_nat_gt ((1 / x) / ((q : ℝ) - 1))
    refine ⟨-(M : ℤ), ?_⟩
    have h1 : 1 / x < (M : ℝ) * ((q : ℝ) - 1) := (div_lt_iff₀ h_step_pos).mp hM
    have h2 : 1 + (M : ℝ) * ((q : ℝ) - 1) ≤ (q : ℝ) ^ M := base_pow_ge_linear q hq M
    have h_inv_lt : 1 / x < (q : ℝ) ^ M := by linarith
    have h_pow_pos : (0 : ℝ) < (q : ℝ) ^ M := pow_pos hq_pos M
    have h_neg_lt : (q : ℝ) ^ (-(M : ℤ)) < x := by
      rw [zpow_neg, zpow_natCast, inv_eq_one_div]
      rw [div_lt_iff₀ h_pow_pos]
      have h_mul : 1 < (q : ℝ) ^ M * x := by
        have := (div_lt_iff₀ hx).mp h_inv_lt
        linarith
      linarith
    intro m hm
    have h_lt_pow : (q : ℝ) ^ (-(M : ℤ)) < (q : ℝ) ^ m := lt_trans h_neg_lt hm
    have h_lt_int : -(M : ℤ) < m := h_mono.lt_iff_lt.mp h_lt_pow
    exact le_of_lt h_lt_int
  -- Milestone 3: Extract the least integer `k` with `x < q ^ k` and set `p = k - 1`.
  obtain ⟨k, hk_mem, hk_min⟩ := Int.exists_least_of_bdd h_bdd_below h_nonempty
  have h_pred_not : ¬ P (k - 1) := by
    intro h_pred
    have h_le : k ≤ k - 1 := hk_min (k - 1) h_pred
    linarith
  have h_lower : (q : ℝ) ^ (k - 1) ≤ x := not_lt.mp h_pred_not
  have h_upper : x < (q : ℝ) ^ ((k - 1) + 1) := by
    simpa only [sub_add_cancel] using hk_mem
  -- Milestone 4: Establish uniqueness by strict monotonicity of `m ↦ q ^ m`.
  refine ⟨k - 1, ⟨h_lower, h_upper⟩, ?_⟩
  intro p' ⟨hp'_lo, hp'_hi⟩
  by_contra h_ne
  rcases lt_or_gt_of_ne h_ne with h_lt | h_gt
  · have h_succ_le : p' + 1 ≤ k - 1 := Int.add_one_le_iff.mpr h_lt
    have h_pow_le : (q : ℝ) ^ (p' + 1) ≤ (q : ℝ) ^ (k - 1) := h_mono.monotone h_succ_le
    linarith
  · have h_succ_le : (k - 1) + 1 ≤ p' := Int.add_one_le_iff.mpr h_gt
    have h_pow_le : (q : ℝ) ^ ((k - 1) + 1) ≤ (q : ℝ) ^ p' := h_mono.monotone h_succ_le
    linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `positional_order_exists_unique` are jointly satisfiable
by base `q = 10` and a non-integer positive real number `x = 3 / 2`.
-/
lemma positional_order_exists_unique_witness :
    ∃ (q : ℕ) (x : ℝ),
      1 < q ∧
      0 < x ∧
      x ≠ 1 := by
  refine ⟨10, 3 / 2, by norm_num, by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.positional_base_zpow_strict_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positional_base_zpow_strict_mono

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.positional_order_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positional_order_exists_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.positional_order_exists_unique_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms positional_order_exists_unique_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
