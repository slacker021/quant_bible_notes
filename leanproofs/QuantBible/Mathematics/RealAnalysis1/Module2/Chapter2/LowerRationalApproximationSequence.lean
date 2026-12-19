-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 2 - The Most Important Classes of Real Numbers and Computational Aspects
# Target: Theorem: Existence, Uniqueness, and Monotonicity of Lower Rational Approximations
# Markdown Proof: [[Proof of the Lower Rational Approximation Sequence]]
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
Extracts the unique natural digit `d < q` bracketing a non-negative remainder `ρ < q * h`
in multiples of a strictly positive step size `h`.
-/
private lemma exists_unique_digit_step
    (q : ℕ)
    (h ρ : ℝ)
    (hh : 0 < h)
    (hρ_lo : 0 ≤ ρ)
    (hρ_hi : ρ < (q : ℝ) * h) :
    ∃! d : ℕ, d < q ∧ (d : ℝ) * h ≤ ρ ∧ ρ < ((d : ℝ) + 1) * h := by
  have h_div_nonneg : 0 ≤ ρ / h := div_nonneg hρ_lo (le_of_lt hh)
  have h_div_lt : ρ / h < (q : ℝ) := (div_lt_iff₀ hh).mpr hρ_hi
  let d : ℕ := Nat.floor (ρ / h)
  have hd_le : (d : ℝ) ≤ ρ / h := Nat.floor_le h_div_nonneg
  have hd_lt_succ : ρ / h < (d : ℝ) + 1 := Nat.lt_floor_add_one (ρ / h)
  have hd_lt_q : d < q := by
    have h_real : (d : ℝ) < (q : ℝ) := lt_of_le_of_lt hd_le h_div_lt
    exact_mod_cast h_real
  have h_lo : (d : ℝ) * h ≤ ρ := (le_div_iff₀ hh).mp hd_le
  have h_hi : ρ < ((d : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hd_lt_succ
  refine ⟨d, ⟨hd_lt_q, h_lo, h_hi⟩, ?_⟩
  intro d' ⟨_, hd'_lo, hd'_hi⟩
  have h1 : (d' : ℝ) < (d : ℝ) + 1 := by
    have : (d' : ℝ) * h < ((d : ℝ) + 1) * h := lt_of_le_of_lt hd'_lo h_hi
    exact lt_of_mul_lt_mul_right this (le_of_lt hh)
  have h2 : (d : ℝ) < (d' : ℝ) + 1 := by
    have : (d : ℝ) * h < ((d' : ℝ) + 1) * h := lt_of_le_of_lt h_lo hd'_hi
    exact lt_of_mul_lt_mul_right this (le_of_lt hh)
  have h1_nat : d' < d + 1 := by exact_mod_cast h1
  have h2_nat : d < d' + 1 := by exact_mod_cast h2
  omega

/--
Relates consecutive base-`q` negative-shifted powers: `q * q ^ (p - (k + 1)) = q ^ (p - k)`.
-/
private lemma base_zpow_step (q : ℕ) (hq : 1 < q) (p : ℤ) (k : ℕ) :
    (q : ℝ) * (q : ℝ) ^ (p - ((k + 1 : ℕ) : ℤ)) = (q : ℝ) ^ (p - (k : ℤ)) := by
  have hq_ne : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
    exact ne_of_gt this
  calc
    (q : ℝ) * (q : ℝ) ^ (p - ((k + 1 : ℕ) : ℤ))
      = (q : ℝ) ^ (1 : ℤ) * (q : ℝ) ^ (p - ((k + 1 : ℕ) : ℤ)) := by rw [zpow_one]
    _ = (q : ℝ) ^ (1 + (p - ((k + 1 : ℕ) : ℤ))) := (zpow_add₀ hq_ne _ _).symm
    _ = (q : ℝ) ^ (p - (k : ℤ)) := by
        congr 1
        push_cast
        ring

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Establishes by induction that for every `n : ℕ`, there exists a unique `(n + 1)`-tuple
of base-`q` digits `(α_0, ..., α_n)` with `1 ≤ α_0 < q` and `α_j < q` whose rational
partial sum `r_n = ∑ j ≤ n, α_j * q ^ (p - j)` satisfies `r_n ≤ x < r_n + q ^ (p - n)`.
-/
theorem lower_rational_approx_exists_unique
    (q : ℕ)
    (hq : 1 < q)
    (x : ℝ)
    (hx : 0 < x)
    (p : ℤ)
    (h_order_lo : (q : ℝ) ^ p ≤ x)
    (h_order_hi : x < (q : ℝ) ^ (p + 1))
    (n : ℕ) :
    ∃! α : Fin (n + 1) → ℕ,
      (∀ j : Fin (n + 1), α j < q) ∧
      1 ≤ α ⟨0, Nat.zero_lt_succ n⟩ ∧
      (∑ j : Fin (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) ≤ x ∧
      x < (∑ j : Fin (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) + (q : ℝ) ^ (p - (n : ℤ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  induction n with
  | zero =>
    -- Milestone 1 (Base Step): Determine the leading digit `α_0 ∈ {1, ..., q - 1}`.
    have h_step_pos : (0 : ℝ) < (q : ℝ) ^ p := zpow_pos hq_pos p
    have h_x_lt : x < (q : ℝ) * (q : ℝ) ^ p := by
      have h_eq : (q : ℝ) ^ (p + 1) = (q : ℝ) * (q : ℝ) ^ p := by
        rw [zpow_add_one₀ hq_ne, mul_comm]
      linarith
    obtain ⟨d, ⟨hd_lt, hd_lo, hd_hi⟩, hd_uniq⟩ :=
      exists_unique_digit_step q ((q : ℝ) ^ p) x h_step_pos (le_of_lt hx) h_x_lt
    have hd_pos : 1 ≤ d := by
      by_contra h_zero
      have hd0 : d = 0 := by omega
      rw [hd0] at hd_hi
      simp only [Nat.cast_zero, zero_add, one_mul] at hd_hi
      linarith
    refine ⟨fun _ => d, ?_, ?_⟩
    · refine ⟨fun _ => hd_lt, hd_pos, ?_, ?_⟩
      · simpa using hd_lo
      · simpa [add_mul, one_mul] using hd_hi
    · intro β ⟨hβ_lt, _, hβ_lo, hβ_hi⟩
      have hβ0_eq : β ⟨0, Nat.zero_lt_succ 0⟩ = d := by
        apply hd_uniq (β ⟨0, Nat.zero_lt_succ 0⟩)
        refine ⟨hβ_lt ⟨0, Nat.zero_lt_succ 0⟩, ?_, ?_⟩
        · simpa using hβ_lo
        · simpa [add_mul, one_mul] using hβ_hi
      funext j
      have hj : j = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (by omega)
      rw [hj]
      exact hβ0_eq
  | succ k ih =>
    -- Milestone 2 (Inductive Step): Extend the unique prefix `α_prev` by one digit `d`.
    obtain ⟨α_prev, ⟨hα_lt, hα_first, hα_lo, hα_hi⟩, hα_uniq⟩ := ih
    let r_k : ℝ := ∑ j : Fin (k + 1), (α_prev j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))
    let h_next : ℝ := (q : ℝ) ^ (p - ((k + 1 : ℕ) : ℤ))
    have hh_pos : 0 < h_next := zpow_pos hq_pos _
    have h_rem_nonneg : 0 ≤ x - r_k := sub_nonneg.mpr hα_lo
    have h_rem_lt : x - r_k < (q : ℝ) * h_next := by
      have h_step_eq : (q : ℝ) * h_next = (q : ℝ) ^ (p - (k : ℤ)) := base_zpow_step q hq p k
      linarith
    obtain ⟨d, ⟨hd_lt, hd_lo, hd_hi⟩, hd_uniq⟩ :=
      exists_unique_digit_step q h_next (x - r_k) hh_pos h_rem_nonneg h_rem_lt
    let α_ext : Fin (k + 2) → ℕ := Fin.snoc α_prev d
    have h_sum_ext :
        (∑ j : Fin (k + 2), (α_ext j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) = r_k + (d : ℝ) * h_next := by
      rw [Fin.sum_univ_castSucc]
      have h_init :
          (∑ i : Fin (k + 1), (α_ext i.castSucc : ℝ) * (q : ℝ) ^ (p - ((i.castSucc : Fin (k + 2)) : ℤ))) =
            r_k := by
        apply Finset.sum_congr rfl
        intro i _
        simp [α_ext, Fin.snoc_castSucc]
      rw [h_init]
      simp [α_ext, Fin.snoc_last, h_next]
    refine ⟨α_ext, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simpa [α_ext] using hd_lt
        · intro i
          simpa [α_ext] using hα_lt i
      · have h0_eq : (⟨0, Nat.zero_lt_succ (k + 1)⟩ : Fin (k + 2)) =
            (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc := rfl
        rw [h0_eq]
        simpa [α_ext] using hα_first
      · rw [h_sum_ext]
        linarith
      · rw [h_sum_ext]
        have : x - r_k < (d : ℝ) * h_next + h_next := by linarith
        linarith
    · -- Milestone 3 (Uniqueness of the Extended Tuple): Match prefix via IH, then match last digit.
      intro β ⟨hβ_lt, hβ_first, hβ_lo, hβ_hi⟩
      let β_prev : Fin (k + 1) → ℕ := fun i => β i.castSucc
      let b_last : ℕ := β (Fin.last (k + 1))
      let s_k : ℝ := ∑ i : Fin (k + 1), (β_prev i : ℝ) * (q : ℝ) ^ (p - (i : ℤ))
      have h_sum_β :
          (∑ j : Fin (k + 2), (β j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) = s_k + (b_last : ℝ) * h_next := by
        rw [Fin.sum_univ_castSucc]
        rfl
      have hb_lt_q : b_last < q := hβ_lt (Fin.last (k + 1))
      have hb_le_real : ((b_last : ℝ) + 1) ≤ (q : ℝ) := by
        have : b_last + 1 ≤ q := hb_lt_q
        exact_mod_cast this
      have h_step_eq : (q : ℝ) * h_next = (q : ℝ) ^ (p - (k : ℤ)) := base_zpow_step q hq p k
      have hs_lo : s_k ≤ x := by
        have h_term_nonneg : 0 ≤ (b_last : ℝ) * h_next := by positivity
        linarith
      have hs_hi : x < s_k + (q : ℝ) ^ (p - (k : ℤ)) := by
        have h_mul_le : ((b_last : ℝ) + 1) * h_next ≤ (q : ℝ) * h_next :=
          mul_le_mul_of_nonneg_right hb_le_real (le_of_lt hh_pos)
        linarith
      have h_prev_eq : β_prev = α_prev :=
        hα_uniq β_prev ⟨fun i => hβ_lt i.castSucc, hβ_first, hs_lo, hs_hi⟩
      have h_sk_eq : s_k = r_k := by
        simp only [s_k, r_k, h_prev_eq]
      have h_last_eq : b_last = d := by
        apply hd_uniq b_last
        refine ⟨hb_lt_q, ?_, ?_⟩
        · linarith
        · linarith
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simpa [α_ext, b_last] using h_last_eq
      · intro i
        have := congr_fun h_prev_eq i
        simpa [α_ext, β_prev] using this

/--
Establishes the existence of the infinite base-`q` digit sequence `α : ℕ → ℕ`
whose rational partial sums `r n = ∑ j ∈ Finset.range (n + 1), α j * q ^ (p - j)`
bracket `x` for every `n : ℕ` and form a monotonically non-decreasing sequence.
-/
theorem lower_rational_approx_sequence_monotone
    (q : ℕ)
    (hq : 1 < q)
    (x : ℝ)
    (hx : 0 < x)
    (p : ℤ)
    (h_order_lo : (q : ℝ) ^ p ≤ x)
    (h_order_hi : x < (q : ℝ) ^ (p + 1)) :
    ∃ α : ℕ → ℕ,
      1 ≤ α 0 ∧
      (∀ j : ℕ, α j < q) ∧
      (∀ n : ℕ,
        (∑ j ∈ Finset.range (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) ≤ x ∧
        x < (∑ j ∈ Finset.range (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) +
          (q : ℝ) ^ (p - (n : ℤ))) ∧
      Monotone (fun n : ℕ => ∑ j ∈ Finset.range (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  -- Milestone 1: Extract the unique finite prefix `tuple n` at each precision `n` and define `α n`.
  have h_exists_tuple : ∀ n : ℕ, ∃ α : Fin (n + 1) → ℕ,
      (∀ j : Fin (n + 1), α j < q) ∧
      1 ≤ α ⟨0, Nat.zero_lt_succ n⟩ ∧
      (∑ j : Fin (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) ≤ x ∧
      x < (∑ j : Fin (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) + (q : ℝ) ^ (p - (n : ℤ)) :=
    fun n => (lower_rational_approx_exists_unique q hq x hx p h_order_lo h_order_hi n).exists
  choose tuple h_tuple using h_exists_tuple
  -- Milestone 2: Show coherence of prefixes: `tuple m` agrees with `tuple n` on `j ≤ m ≤ n`.
  have h_prefix_step : ∀ k : ℕ, ∀ j : Fin (k + 1), tuple (k + 1) j.castSucc = tuple k j := by
    intro k
    have h_res : (fun i : Fin (k + 1) => tuple (k + 1) i.castSucc) = tuple k := by
      apply (lower_rational_approx_exists_unique q hq x hx p h_order_lo h_order_hi k).unique
      · obtain ⟨h_lt, h_first, h_lo, h_hi⟩ := h_tuple (k + 1)
        let b_last := tuple (k + 1) (Fin.last (k + 1))
        let h_next := (q : ℝ) ^ (p - ((k + 1 : ℕ) : ℤ))
        have hh_pos : 0 < h_next := zpow_pos hq_pos _
        have h_split :
            (∑ j : Fin (k + 2), (tuple (k + 1) j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) =
              (∑ i : Fin (k + 1), (tuple (k + 1) i.castSucc : ℝ) * (q : ℝ) ^ (p - (i : ℤ))) +
                (b_last : ℝ) * h_next := by
          rw [Fin.sum_univ_castSucc]
          rfl
        have hb_lt : b_last < q := h_lt (Fin.last (k + 1))
        have hb_le : ((b_last : ℝ) + 1) ≤ (q : ℝ) := by exact_mod_cast hb_lt
        have h_step_eq : (q : ℝ) * h_next = (q : ℝ) ^ (p - (k : ℤ)) := base_zpow_step q hq p k
        refine ⟨fun i => h_lt i.castSucc, h_first, ?_, ?_⟩
        · have : 0 ≤ (b_last : ℝ) * h_next := by positivity
          linarith
        · have : ((b_last : ℝ) + 1) * h_next ≤ (q : ℝ) * h_next :=
            mul_le_mul_of_nonneg_right hb_le (le_of_lt hh_pos)
          linarith
      · exact h_tuple k
    intro j
    exact congr_fun h_res j
  let α : ℕ → ℕ := fun m => tuple m (Fin.last m)
  -- Milestone 3: Verify digit bounds, partial sum bracketing, and monotonicity.
  refine ⟨α, ?_, ?_, ?_, ?_⟩
  · exact (h_tuple 0).2.1
  · intro j
    exact (h_tuple j).1 (Fin.last j)
  · intro n
    have h_eq_sum :
        (∑ j ∈ Finset.range (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) =
          ∑ j : Fin (n + 1), (tuple n j : ℝ) * (q : ℝ) ^ (p - (j : ℤ)) := by
      induction n with
      | zero =>
        simp [α]
      | succ m ih =>
        rw [Finset.sum_range_succ, Fin.sum_univ_castSucc]
        have h_init :
            (∑ i : Fin (m + 1), (tuple (m + 1) i.castSucc : ℝ) * (q : ℝ) ^ (p - ((i.castSucc : Fin (m + 2)) : ℤ))) =
              ∑ i : Fin (m + 1), (tuple m i : ℝ) * (q : ℝ) ^ (p - (i : ℤ)) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [h_prefix_step m i]
          rfl
        rw [h_init, ← ih]
        simp [α]
    rw [h_eq_sum]
    exact ⟨(h_tuple n).2.2.1, (h_tuple n).2.2.2⟩
  · apply monotone_nat_of_le_succ
    intro n
    have h_succ :
        (∑ j ∈ Finset.range (n + 1 + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) =
          (∑ j ∈ Finset.range (n + 1), (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) +
            (α (n + 1) : ℝ) * (q : ℝ) ^ (p - ((n + 1 : ℕ) : ℤ)) :=
      Finset.sum_range_succ (fun j => (α j : ℝ) * (q : ℝ) ^ (p - (j : ℤ))) (n + 1)
    have h_term_nonneg : 0 ≤ (α (n + 1) : ℝ) * (q : ℝ) ^ (p - ((n + 1 : ℕ) : ℤ)) := by
      have h_pow_pos : (0 : ℝ) < (q : ℝ) ^ (p - ((n + 1 : ℕ) : ℤ)) := zpow_pos hq_pos _
      positivity
    linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of `lower_rational_approx_exists_unique` and
`lower_rational_approx_sequence_monotone` are jointly satisfiable by base `q = 10`,
`x = 15`, and order `p = 1`.
-/
lemma lower_rational_approx_witness :
    ∃ (q : ℕ) (x : ℝ) (p : ℤ),
      1 < q ∧
      0 < x ∧
      (q : ℝ) ^ p ≤ x ∧
      x < (q : ℝ) ^ (p + 1) ∧
      (q : ℝ) ^ p < x := by
  refine ⟨10, 15, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.lower_rational_approx_exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lower_rational_approx_exists_unique

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.lower_rational_approx_sequence_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lower_rational_approx_sequence_monotone

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.lower_rational_approx_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lower_rational_approx_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2
