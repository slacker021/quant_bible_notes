-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.ArchimedeanCorollaries
import QuantBible.Mathematics.RealAnalysis1.Module2.Chapter2.BernoullisInequality

/-!
# Volume: Real Analysis 1 — Module 2: The Space of Real Numbers
# Chapter: Chapter 3 - Basic Lemmas Connected with the Completeness of the Real Numbers
# Target: Lemma: The Borel-Lebesgue Principle
# Markdown Proof: [[Proof of the Borel-Lebesgue Principle]]
# Primary Source: V. A. Zorich, *Mathematical Analysis I*, 2nd ed., Springer, 2015,
  Chapter 2, Section 2.3 (ISBN 978-3-662-48790-7)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3

-- Zone 4: Private Algebraic Helper Lemmas

/--
Establishes that if a closed interval `[x, y]` admits no finite subcover from `U`,
then at least one of its two closed halves `[x, (x + y) / 2]` or `[(x + y) / 2, y]`
also admits no finite subcover from `U`.
-/
private lemma no_fin_cover_bisect
    {ι : Type*}
    (U : ι → Set ℝ)
    (x y : ℝ)
    (h_no : ¬ ∃ s : Finset ι, Set.Icc x y ⊆ ⋃ i ∈ s, U i) :
    (¬ ∃ s : Finset ι, Set.Icc x ((x + y) / 2) ⊆ ⋃ i ∈ s, U i) ∨
      (¬ ∃ s : Finset ι, Set.Icc ((x + y) / 2) y ⊆ ⋃ i ∈ s, U i) := by
  by_contra h_both
  push Not at h_both
  obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩ := h_both
  classical
  refine h_no ⟨s₁ ∪ s₂, ?_⟩
  intro z hz
  by_cases hzm : z ≤ (x + y) / 2
  · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hs₁ ⟨hz.1, hzm⟩)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_left s₂ hi, hzi⟩
  · have hmz : (x + y) / 2 ≤ z := le_of_not_ge hzm
    obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hs₂ ⟨hmz, hz.2⟩)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_union_right s₁ hi, hzi⟩

/--
Establishes that for every non-negative real number `d` and strictly positive `ε`,
there exists a natural number `n` such that `d / 2 ^ n < ε`, using Bernoulli's inequality
and the Archimedean corollary.
-/
private lemma exists_pow_two_div_lt
    (d ε : ℝ)
    (hd : 0 ≤ d)
    (hε : 0 < ε) :
    ∃ n : ℕ, d / (2 : ℝ) ^ n < ε := by
  by_cases hd0 : d = 0
  · refine ⟨0, ?_⟩
    subst hd0
    simpa using hε
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have h_ratio_pos : 0 < ε / d := div_pos hε hd_pos
    obtain ⟨n, hn_pos, _, hn_lt⟩ :=
      Chapter2.exists_nat_inv_lt (ε / d) h_ratio_pos
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have h_bern : (1 : ℝ) + (n : ℝ) * 1 ≤ (1 + (1 : ℝ)) ^ n :=
      Chapter2.bernoulli_inequality 1 (by norm_num) n hn_pos
    have h_n_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
      have h_two : (1 + (1 : ℝ)) ^ n = (2 : ℝ) ^ n := by norm_num
      linarith
    have h_pow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h_d_div_n : d / (n : ℝ) < ε := by
      have h1 : (1 / (n : ℝ)) * d < (ε / d) * d := mul_lt_mul_of_pos_right hn_lt hd_pos
      rw [div_mul_cancel₀ _ hd0, one_div, inv_mul_eq_div] at h1
      exact h1
    exact ⟨n, lt_of_le_of_lt (div_le_div_of_nonneg_left hd hn_real_pos h_n_le_pow) h_d_div_n⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes the Borel-Lebesgue Principle: every cover of a closed and bounded interval
`[a, b]` by a family of open intervals admits a finite subcover.
-/
theorem borel_lebesgue_principle
    {ι : Type*}
    (a b : ℝ)
    (U : ι → Set ℝ)
    (h_open : ∀ i : ι, ∃ α β : ℝ, U i = Set.Ioo α β)
    (h_cover : Set.Icc a b ⊆ ⋃ i : ι, U i) :
    ∃ s : Finset ι, Set.Icc a b ⊆ ⋃ i ∈ s, U i := by
  -- Milestone 1: Handle the degenerate case `b < a` where `[a, b]` is empty.
  by_cases h_ab : a ≤ b
  swap
  · refine ⟨∅, ?_⟩
    intro x hx
    exact False.elim (h_ab (le_trans hx.1 hx.2))
  -- Milestone 2: Assume for contradiction that `[a, b]` admits no finite subcover.
  by_contra h_no_fin
  classical
  -- Milestone 3: Construct the nested bisection sequence `I_n = [a_n, b_n]`.
  let step : ℝ × ℝ → ℝ × ℝ := fun p =>
    let m := (p.1 + p.2) / 2
    if ¬ ∃ s : Finset ι, Set.Icc p.1 m ⊆ ⋃ i ∈ s, U i then (p.1, m) else (m, p.2)
  let I : ℕ → ℝ × ℝ := Nat.rec (a, b) (fun _ p => step p)
  let a_seq : ℕ → ℝ := fun n => (I n).1
  let b_seq : ℕ → ℝ := fun n => (I n).2
  have h_props : ∀ n : ℕ,
      a_seq n ≤ b_seq n ∧
      (¬ ∃ s : Finset ι, Set.Icc (a_seq n) (b_seq n) ⊆ ⋃ i ∈ s, U i) ∧
      b_seq n - a_seq n = (b - a) / (2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      refine ⟨h_ab, h_no_fin, ?_⟩
      simp [a_seq, b_seq, I]
    | succ k ih =>
      obtain ⟨hk_le, hk_no, hk_len⟩ := ih
      have h_bisect := no_fin_cover_bisect U (a_seq k) (b_seq k) hk_no
      by_cases h_left : ¬ ∃ s : Finset ι,
          Set.Icc (a_seq k) ((a_seq k + b_seq k) / 2) ⊆ ⋃ i ∈ s, U i
      · have h_step_eq : I (k + 1) = (a_seq k, (a_seq k + b_seq k) / 2) := by
          change step (I k) = ((I k).1, ((I k).1 + (I k).2) / 2)
          dsimp only [step]
          rw [ite_eq_left_of_eq_true]
          exact eq_true h_left
        have ha_next : a_seq (k + 1) = a_seq k := by
          dsimp [a_seq]; rw [h_step_eq]
        have hb_next : b_seq (k + 1) = (a_seq k + b_seq k) / 2 := by
          dsimp [b_seq]; rw [h_step_eq]
        rw [ha_next, hb_next]
        refine ⟨by linarith, h_left, ?_⟩
        calc
          (a_seq k + b_seq k) / 2 - a_seq k = (b_seq k - a_seq k) / 2 := by ring
          _ = ((b - a) / (2 : ℝ) ^ k) / 2 := by rw [hk_len]
          _ = (b - a) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
      · have h_right : ¬ ∃ s : Finset ι,
            Set.Icc ((a_seq k + b_seq k) / 2) (b_seq k) ⊆ ⋃ i ∈ s, U i :=
          h_bisect.resolve_left h_left
        have h_step_eq : I (k + 1) = ((a_seq k + b_seq k) / 2, b_seq k) := by
          change step (I k) = (((I k).1 + (I k).2) / 2, (I k).2)
          dsimp only [step]
          rw [ite_eq_right_of_eq_false]
          exact eq_false h_left
        have ha_next : a_seq (k + 1) = (a_seq k + b_seq k) / 2 := by
          dsimp [a_seq]; rw [h_step_eq]
        have hb_next : b_seq (k + 1) = b_seq k := by
          dsimp [b_seq]; rw [h_step_eq]
        rw [ha_next, hb_next]
        refine ⟨by linarith, h_right, ?_⟩
        calc
          b_seq k - (a_seq k + b_seq k) / 2 = (b_seq k - a_seq k) / 2 := by ring
          _ = ((b - a) / (2 : ℝ) ^ k) / 2 := by rw [hk_len]
          _ = (b - a) / (2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
  have h_mono_step : ∀ n : ℕ, a_seq n ≤ a_seq (n + 1) ∧ b_seq (n + 1) ≤ b_seq n := by
    intro n
    have hk_le : a_seq n ≤ b_seq n := (h_props n).1
    change (I n).1 ≤ (step (I n)).1 ∧ (step (I n)).2 ≤ (I n).2
    dsimp only [step]
    split_ifs <;> constructor <;> linarith
  have h_a_mono : ∀ m n : ℕ, m ≤ n → a_seq m ≤ a_seq n := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans ih (h_mono_step k).1
  have h_b_anti : ∀ m n : ℕ, m ≤ n → b_seq n ≤ b_seq m := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact le_trans (h_mono_step k).2 ih
  have h_cross : ∀ m n : ℕ, a_seq m ≤ b_seq n := by
    intro m n
    have h_am := h_a_mono m (max m n) (le_max_left m n)
    have h_bn := h_b_anti n (max m n) (le_max_right m n)
    have h_mid := (h_props (max m n)).1
    linarith
  -- Milestone 4: Obtain a common point `c ∈ ⋂ n, [a_n, b_n]` via the supremum of `{a_n}`.
  let A : Set ℝ := Set.range a_seq
  have h_A_nonempty : A.Nonempty := ⟨a_seq 0, 0, rfl⟩
  have h_A_bdd : BddAbove A := by
    refine ⟨b_seq 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    exact h_cross m 0
  let c : ℝ := sSup A
  have h_c_mem : ∀ n : ℕ, c ∈ Set.Icc (a_seq n) (b_seq n) := by
    intro n
    refine ⟨le_csSup h_A_bdd ⟨n, rfl⟩, ?_⟩
    refine csSup_le h_A_nonempty ?_
    rintro _ ⟨m, rfl⟩
    exact h_cross m n
  -- Milestone 5: Cover `c` by a single open interval `U i = (α, β)` and define `ε`.
  have h_c_in_ab : c ∈ Set.Icc a b := by
    simpa [a_seq, b_seq, I] using h_c_mem 0
  obtain ⟨i, hi_mem⟩ := Set.mem_iUnion.mp (h_cover h_c_in_ab)
  obtain ⟨α, β, h_Ui⟩ := h_open i
  have h_c_Ioo : α < c ∧ c < β := by
    rw [h_Ui] at hi_mem
    exact hi_mem
  let ε : ℝ := min (c - α) (β - c)
  have h_eps_pos : 0 < ε := lt_min (sub_pos.mpr h_c_Ioo.1) (sub_pos.mpr h_c_Ioo.2)
  -- Milestone 6: Choose `n` with `|I_n| = (b - a) / 2 ^ n < ε` and embed `I_n ⊆ U i`.
  obtain ⟨n, hn_lt⟩ := exists_pow_two_div_lt (b - a) ε (sub_nonneg.mpr h_ab) h_eps_pos
  have h_len_n : b_seq n - a_seq n < ε := by
    rw [(h_props n).2.2]
    exact hn_lt
  have h_sub_Ui : Set.Icc (a_seq n) (b_seq n) ⊆ ⋃ j ∈ ({i} : Finset ι), U j := by
    intro x hx
    have hc_n := h_c_mem n
    have h_eps_left : ε ≤ c - α := min_le_left _ _
    have h_eps_right : ε ≤ β - c := min_le_right _ _
    have hx_gt : α < x := by linarith [hx.1, hc_n.2, h_len_n, h_eps_left]
    have hx_lt : x < β := by linarith [hx.2, hc_n.1, h_len_n, h_eps_right]
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_singleton_self i, ?_⟩
    rw [h_Ui]
    exact ⟨hx_gt, hx_lt⟩
  exact (h_props n).2.1 ⟨{i}, h_sub_Ui⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that all premises of `borel_lebesgue_principle` are jointly satisfiable
by a non-degenerate interval `[0, 1]` and a non-trivial family of distinct open intervals.
-/
lemma borel_lebesgue_principle_witness :
    ∃ (ι : Type) (a b : ℝ) (U : ι → Set ℝ),
      a < b ∧
      (Set.Icc a b).Nonempty ∧
      (∃ i j : ι, U i ≠ U j) ∧
      (∀ i : ι, ∃ α β : ℝ, U i = Set.Ioo α β) ∧
      Set.Icc a b ⊆ ⋃ i : ι, U i := by
  refine ⟨Bool, 0, 1, fun t => if t then Set.Ioo 0 2 else Set.Ioo (-1) 1,
    by norm_num, ⟨0, by norm_num, by norm_num⟩, ?_, ?_, ?_⟩
  · refine ⟨true, false, ?_⟩
    intro h_eq
    dsimp at h_eq
    have h_mem : (3 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := by norm_num
    rw [h_eq] at h_mem
    linarith [h_mem.2]
  · intro t
    cases t
    · exact ⟨-1, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
  · intro x hx
    by_cases hx_half : x ≤ 1 / 2
    · exact Set.mem_iUnion.mpr ⟨false, by dsimp; exact ⟨by linarith [hx.1], by linarith⟩⟩
    · exact Set.mem_iUnion.mpr ⟨true, by dsimp; exact ⟨by linarith, by linarith [hx.2]⟩⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.borel_lebesgue_principle' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borel_lebesgue_principle

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3.borel_lebesgue_principle_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms borel_lebesgue_principle_witness

end QuantBible.Mathematics.RealAnalysis1.Module2.Chapter3
