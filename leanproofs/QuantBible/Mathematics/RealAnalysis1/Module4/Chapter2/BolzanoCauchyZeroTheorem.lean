-- Zone 1: Targeted Imports (Anchored to lakefile.toml)
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Real Analysis 1 / Module 4 - Continuity
# Chapter: Chapter 2
# Target: Theorem: Bolzano-Cauchy Zero Theorem
# Markdown Proof: [[Proof of the Bolzano-Cauchy Zero Theorem]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Theorem 4.23
  (ISBN: 978-0070542358); Abbott, *Understanding Analysis*, 2nd ed., 2015, Theorem 4.5.1
  (ISBN: 978-1493927111)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
  The function `f : [a, b] → ℝ` is represented as a total function `f : ℝ → ℝ` with
  continuity constrained to `Set.Icc a b` via `ContinuousOn f (Set.Icc a b)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- No novel definitions are required; canonical Mathlib types are used directly.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Performs one step of the bisection algorithm on an interval `[p.1, p.2]`, keeping the
subinterval whose left endpoint has non-positive function value and whose right endpoint
has strictly positive function value.
-/
private noncomputable def bisect_step (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := by
  classical
  exact if f ((p.1 + p.2) / 2) ≤ 0 then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)

/--
Generates the `n`-th nested bisection interval starting from `[a, b]`.
-/
private noncomputable def bisect_interval (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | n + 1 => bisect_step f (bisect_interval f a b n)

/--
Unfolds one recursion step of `bisect_interval` without expanding the underlying match.
-/
private lemma bisect_interval_succ (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    bisect_interval f a b (n + 1) = bisect_step f (bisect_interval f a b n) :=
  rfl

/--
Establishes the length identity `b_n - a_n = (b - a) / 2^n` for the bisection intervals.
-/
private lemma bisect_interval_length (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    (bisect_interval f a b n).2 - (bisect_interval f a b n).1 = (b - a) / (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp [bisect_interval]
  | succ n ih =>
    have h_step :
        (bisect_interval f a b (n + 1)).2 - (bisect_interval f a b (n + 1)).1 =
          ((bisect_interval f a b n).2 - (bisect_interval f a b n).1) / 2 := by
      rw [bisect_interval_succ]
      unfold bisect_step
      split_ifs <;> ring
    rw [h_step, ih, div_div, pow_succ]

/--
Establishes the endpoint invariants of the bisection sequence: `a_n ≤ b_n`, `f(a_n) ≤ 0`,
and `0 < f(b_n)` for every `n : ℕ`.
-/
private lemma bisect_interval_invariant
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_fa : f a < 0)
    (h_fb : 0 < f b)
    (n : ℕ) :
    (bisect_interval f a b n).1 ≤ (bisect_interval f a b n).2 ∧
    f (bisect_interval f a b n).1 ≤ 0 ∧
    0 < f (bisect_interval f a b n).2 := by
  induction n with
  | zero =>
    exact ⟨le_of_lt h_order, le_of_lt h_fa, h_fb⟩
  | succ n ih =>
    rcases ih with ⟨h_le, h_left, h_right⟩
    rw [bisect_interval_succ]
    unfold bisect_step
    split_ifs with h_mid
    · exact ⟨by linarith, h_mid, h_right⟩
    · push Not at h_mid
      exact ⟨by linarith, h_left, h_mid⟩

/--
Establishes monotonicity of the left endpoints `a_n` and antitonicity of the right
endpoints `b_n` of the bisection intervals.
-/
private lemma bisect_interval_mono_step (f : ℝ → ℝ) (a b : ℝ) (n : ℕ) (h_le :
    (bisect_interval f a b n).1 ≤ (bisect_interval f a b n).2) :
    (bisect_interval f a b n).1 ≤ (bisect_interval f a b (n + 1)).1 ∧
    (bisect_interval f a b (n + 1)).2 ≤ (bisect_interval f a b n).2 := by
  rw [bisect_interval_succ]
  unfold bisect_step
  split_ifs <;> constructor <;> linarith

/--
Extends the one-step monotonicity of the bisection endpoints to arbitrary indices `m ≤ n`.
-/
private lemma bisect_interval_mono
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_fa : f a < 0)
    (h_fb : 0 < f b)
    {m n : ℕ}
    (h_mn : m ≤ n) :
    (bisect_interval f a b m).1 ≤ (bisect_interval f a b n).1 ∧
    (bisect_interval f a b n).2 ≤ (bisect_interval f a b m).2 := by
  induction h_mn with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step k _ ih =>
    have h_inv := bisect_interval_invariant f a b h_order h_fa h_fb k
    have h_step := bisect_interval_mono_step f a b k h_inv.1
    exact ⟨le_trans ih.1 h_step.1, le_trans h_step.2 ih.2⟩

/--
Proves the Bolzano-Cauchy Zero Theorem in the normalized orientation `f a < 0 < f b` via
recursive bisection and Dedekind completeness of `ℝ`.
-/
private lemma bolzano_cauchy_zero_pos_case
    (a b : ℝ)
    (f : ℝ → ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Set.Icc a b))
    (h_fa : f a < 0)
    (h_fb : 0 < f b) :
    ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  let left_seq : ℕ → ℝ := fun n => (bisect_interval f a b n).1
  let right_seq : ℕ → ℝ := fun n => (bisect_interval f a b n).2
  -- Milestone 1: Every right endpoint bounds every left endpoint from above.
  have h_cross : ∀ m n : ℕ, left_seq m ≤ right_seq n := by
    intro m n
    rcases le_total m n with h_mn | h_nm
    · have h_m := bisect_interval_mono f a b h_order h_fa h_fb h_mn
      have h_inv := bisect_interval_invariant f a b h_order h_fa h_fb n
      exact le_trans h_m.1 h_inv.1
    · have h_m := bisect_interval_mono f a b h_order h_fa h_fb h_nm
      have h_inv := bisect_interval_invariant f a b h_order h_fa h_fb m
      exact le_trans h_inv.1 h_m.2
  -- Milestone 2: Every interval `[left_seq n, right_seq n]` lies inside `[a, b]`.
  have h_left_mem : ∀ n : ℕ, left_seq n ∈ Set.Icc a b := by
    intro n
    have h_from_zero := bisect_interval_mono f a b h_order h_fa h_fb (Nat.zero_le n)
    have h_inv := bisect_interval_invariant f a b h_order h_fa h_fb n
    refine ⟨h_from_zero.1, le_trans h_inv.1 h_from_zero.2⟩
  have h_right_mem : ∀ n : ℕ, right_seq n ∈ Set.Icc a b := by
    intro n
    have h_from_zero := bisect_interval_mono f a b h_order h_fa h_fb (Nat.zero_le n)
    have h_inv := bisect_interval_invariant f a b h_order h_fa h_fb n
    refine ⟨le_trans h_from_zero.1 h_inv.1, h_from_zero.2⟩
  -- Milestone 3: Apply completeness of `ℝ` to extract the common limit `ξ`.
  have h_range_ne : (Set.range left_seq).Nonempty := ⟨left_seq 0, 0, rfl⟩
  have h_range_bdd : BddAbove (Set.range left_seq) := by
    refine ⟨b, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (h_left_mem n).2
  obtain ⟨ξ, h_lub⟩ := Real.exists_isLUB h_range_ne h_range_bdd
  have h_left_le_ξ : ∀ n : ℕ, left_seq n ≤ ξ := by
    intro n
    exact h_lub.1 ⟨n, rfl⟩
  have h_ξ_le_right : ∀ n : ℕ, ξ ≤ right_seq n := by
    intro n
    refine h_lub.2 ?_
    rintro _ ⟨m, rfl⟩
    exact h_cross m n
  have h_ξ_mem : ξ ∈ Set.Icc a b := ⟨h_left_le_ξ 0, h_ξ_le_right 0⟩
  -- Milestone 4: Show that for every `δ > 0`, some bisection interval has length `< δ`.
  have h_small_length : ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, right_seq n - left_seq n < δ := by
    intro δ hδ_pos
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / δ)
    refine ⟨n, ?_⟩
    have h_len : right_seq n - left_seq n = (b - a) / (2 : ℝ) ^ n :=
      bisect_interval_length f a b n
    rw [h_len]
    have h_two_pow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have h_nat_lt_pow : (n : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    have h_ratio_lt : (b - a) / δ < (2 : ℝ) ^ n := lt_trans hn h_nat_lt_pow
    have h_mul : b - a < (2 : ℝ) ^ n * δ := (div_lt_iff₀ hδ_pos).mp h_ratio_lt
    exact (div_lt_iff₀ h_two_pow_pos).mpr (by linarith)
  -- Milestone 5: Show `f ξ ≤ 0` by contradiction using continuity at `ξ`.
  have h_fξ_le : f ξ ≤ 0 := by
    by_contra h_not_le
    push Not at h_not_le
    obtain ⟨δ, hδ_pos, h_delta⟩ := Metric.continuousOn_iff.mp h_cont ξ h_ξ_mem (f ξ) h_not_le
    obtain ⟨n, hn⟩ := h_small_length δ hδ_pos
    have h_dist_left : dist (left_seq n) ξ < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (h_left_le_ξ n))]
      linarith [h_ξ_le_right n]
    have h_dist_f : dist (f (left_seq n)) (f ξ) < f ξ :=
      h_delta (left_seq n) (h_left_mem n) h_dist_left
    rw [Real.dist_eq] at h_dist_f
    have h_lower : -f ξ < f (left_seq n) - f ξ := (abs_lt.mp h_dist_f).1
    have h_inv := bisect_interval_invariant f a b h_order h_fa h_fb n
    linarith [h_inv.2.1]
  -- Milestone 6: Show `0 ≤ f ξ` by contradiction using continuity at `ξ`.
  have h_fξ_ge : 0 ≤ f ξ := by
    by_contra h_not_ge
    push Not at h_not_ge
    obtain ⟨δ, hδ_pos, h_delta⟩ :=
      Metric.continuousOn_iff.mp h_cont ξ h_ξ_mem (-f ξ) (by linarith)
    obtain ⟨n, hn⟩ := h_small_length δ hδ_pos
    have h_dist_right : dist (right_seq n) ξ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h_ξ_le_right n))]
      linarith [h_left_le_ξ n]
    have h_dist_f : dist (f (right_seq n)) (f ξ) < -f ξ :=
      h_delta (right_seq n) (h_right_mem n) h_dist_right
    rw [Real.dist_eq] at h_dist_f
    have h_upper : f (right_seq n) - f ξ < -f ξ := (abs_lt.mp h_dist_f).2
    have h_inv := bisect_interval_invariant f a b h_order h_fa h_fb n
    linarith [h_inv.2.2]
  -- Milestone 7: Conclude `f ξ = 0` and exclude the endpoints `a` and `b`.
  have h_fξ_zero : f ξ = 0 := le_antisymm h_fξ_le h_fξ_ge
  have h_ne_a : ξ ≠ a := by
    intro h_eq
    rw [h_eq] at h_fξ_zero
    linarith
  have h_ne_b : ξ ≠ b := by
    intro h_eq
    rw [h_eq] at h_fξ_zero
    linarith
  have h_ξ_oo : ξ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne h_ξ_mem.1 h_ne_a.symm, lt_of_le_of_ne h_ξ_mem.2 h_ne_b⟩
  exact ⟨ξ, h_ξ_oo, h_fξ_zero⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Bolzano-Cauchy Zero Theorem: if `f : ℝ → ℝ` is continuous on a non-degenerate
closed bounded interval `[a, b]` with `a < b` and satisfies `f a * f b < 0`, then there exists
an interior point `ξ ∈ (a, b)` such that `f ξ = 0`.
-/
theorem bolzano_cauchy_zero_theorem
    (a b : ℝ)
    (f : ℝ → ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Set.Icc a b))
    (h_sign : f a * f b < 0) :
    ∃ ξ ∈ Set.Ioo a b, f ξ = 0 := by
  -- Milestone 1: Split `f a * f b < 0` into the two opposite-sign orientations.
  rcases mul_neg_iff.mp h_sign with ⟨h_fa_pos, h_fb_neg⟩ | ⟨h_fa_neg, h_fb_pos⟩
  · -- Case 1: `f a > 0` and `f b < 0`; apply the normalized case to `-f`.
    have h_neg_cont : ContinuousOn (fun x => -f x) (Set.Icc a b) := h_cont.neg
    have h_neg_fa : -f a < 0 := by linarith
    have h_neg_fb : 0 < -f b := by linarith
    obtain ⟨ξ, h_ξ_oo, h_neg_zero⟩ :=
      bolzano_cauchy_zero_pos_case a b (fun x => -f x) h_order h_neg_cont h_neg_fa h_neg_fb
    exact ⟨ξ, h_ξ_oo, by linarith⟩
  · -- Case 2: `f a < 0` and `f b > 0`; apply the normalized case directly.
    exact bolzano_cauchy_zero_pos_case a b f h_order h_cont h_fa_neg h_fb_pos

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `bolzano_cauchy_zero_theorem` are jointly satisfiable by a
non-constant continuous function on a non-empty, nontrivial closed interval.
-/
lemma bolzano_cauchy_zero_theorem_witness :
    ∃ (a b : ℝ) (f : ℝ → ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      f a * f b < 0 ∧
      (Set.Ioo a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ ≠ f x₂) := by
  refine ⟨-1, 1, id, by norm_num, continuousOn_id, by norm_num, ?_, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨-1, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.bolzano_cauchy_zero_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_cauchy_zero_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2.bolzano_cauchy_zero_theorem_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bolzano_cauchy_zero_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module4.Chapter2
