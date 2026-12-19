-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.PigeonholePrinciple
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.GeometricSequences

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Sequences and Their Limits
# Target: Theorem: Periodicity of Rational q-ary Expansions
# Markdown Proof: [[Proof of q-ary Representation Theorem]]
# Signature Fidelity Note: Fractional digits `d : ℕ → ℕ` are 0-indexed (`d n` corresponds to
  `d_{n+1}` in the 1-indexed Markdown proof, weighted by `1 / q^(n+1)`). For negative `x`,
  the canonical `q`-ary expansion is defined by signed magnitude as that of `|x|`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Core Definitions

/--
A canonical `q`-ary expansion of a non-negative real number `x` consists of an integer part
`intPart : ℕ` and a 0-indexed sequence of fractional digits `d : ℕ → ℕ` with `d n < q`,
no infinite tail of `(q - 1)`s, and partial sums converging to `x`.
-/
def IsCanonicalQaryExpansion (q : ℕ) (x : ℝ) (intPart : ℕ) (d : ℕ → ℕ) : Prop :=
  (∀ n : ℕ, d n < q) ∧
  (¬ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → d n = q - 1) ∧
  Filter.Tendsto
    (fun N : ℕ => (intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1))
    Filter.atTop (nhds x)

/--
A digit sequence `d : ℕ → ℕ` is eventually periodic if after some pre-period `k`,
a block of length `p ≥ 1` repeats indefinitely.
-/
def IsEventuallyPeriodic (d : ℕ → ℕ) : Prop :=
  ∃ k p : ℕ, 1 ≤ p ∧ ∀ n : ℕ, k ≤ n → d (n + p) = d n

-- Zone 4: Helper Lemmas Mirroring Propositions 1 and 2

/--
Division-algorithm remainder recurrence for `r_0 / b` in base `q`.
-/
private def qaryRem (q b r₀ : ℕ) : ℕ → ℕ
  | 0 => r₀
  | n + 1 => (q * qaryRem q b r₀ n) % b

/--
Division-algorithm digit sequence for `r_0 / b` in base `q`.
-/
private def qaryDigit (q b r₀ : ℕ) (n : ℕ) : ℕ :=
  (q * qaryRem q b r₀ n) / b

private lemma qaryRem_lt {q b r₀ : ℕ} (hb : 0 < b) (hr₀ : r₀ < b) :
    ∀ n : ℕ, qaryRem q b r₀ n < b
  | 0 => hr₀
  | _ + 1 => Nat.mod_lt _ hb

private lemma qaryDigit_lt_of_pos {q b r₀ : ℕ} (hq : 0 < q) (hb : 0 < b) (hr₀ : r₀ < b) (n : ℕ) :
    qaryDigit q b r₀ n < q := by
  unfold qaryDigit
  have h : qaryRem q b r₀ n < b := qaryRem_lt hb hr₀ n
  exact Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm b q]
    exact Nat.mul_lt_mul_of_pos_left h hq)

private lemma qary_step_eq (q b r₀ n : ℕ) :
    q * qaryRem q b r₀ n = b * qaryDigit q b r₀ n + qaryRem q b r₀ (n + 1) := by
  unfold qaryDigit
  exact (Nat.div_add_mod (q * qaryRem q b r₀ n) b).symm

/--
Step (2) of Proposition 1:
`r_0 / b - ∑_{n=0}^{N-1} d_n / q^{n+1} = r_N / (b * q^N)`.
-/
private lemma qary_partial_sum_error {q b r₀ : ℕ} (hq : 0 < q) (hb : 0 < b) (N : ℕ) :
    (r₀ : ℝ) / (b : ℝ) -
      ∑ n ∈ Finset.range N, (qaryDigit q b r₀ n : ℝ) / (q : ℝ) ^ (n + 1) =
    (qaryRem q b r₀ N : ℝ) / ((b : ℝ) * (q : ℝ) ^ N) := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction N with
  | zero =>
    simp [qaryRem]
  | succ N ih =>
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub, ih]
    have hstep : ((q * qaryRem q b r₀ N : ℕ) : ℝ) =
        ((b * qaryDigit q b r₀ N + qaryRem q b r₀ (N + 1) : ℕ) : ℝ) := by
      exact_mod_cast qary_step_eq q b r₀ N
    push_cast at hstep
    have hpow : (q : ℝ) ^ (N + 1) = (q : ℝ) ^ N * (q : ℝ) := pow_succ (q : ℝ) N
    field_simp [hqR, hbR]
    rw [hpow]
    have hmul := congrArg (fun t : ℝ => (q : ℝ) ^ N * t) hstep
    linarith

/--
Finite telescoping sum:
`∑_{m=0}^{M-1} (q - 1) / q^{m+1} = 1 - (1 / q)^M`.
-/
private lemma geom_tail_sum {q : ℕ} (hq : 2 ≤ q) (M : ℕ) :
    ∑ m ∈ Finset.range M, ((q - 1 : ℕ) : ℝ) / (q : ℝ) ^ (m + 1) =
      1 - (1 / (q : ℝ)) ^ M := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    exact Nat.cast_sub (by omega)
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, hqsub, pow_succ, pow_succ, one_div_pow]
    field_simp [hqR]
    ring

/--
Proposition 1: Every non-negative rational number `x ≥ 0` has an eventually periodic
canonical `q`-ary expansion for any base `q ≥ 2`.
-/
theorem qary_expansion_of_nonneg_rational {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx : 0 ≤ x)
    (hrat : ∃ r : ℚ, (r : ℝ) = x) :
    ∃ (intPart : ℕ) (d : ℕ → ℕ),
      IsCanonicalQaryExpansion q x intPart d ∧ IsEventuallyPeriodic d := by
  rcases hrat with ⟨r, hr⟩
  have hr_nonneg : 0 ≤ r := by
    exact_mod_cast (hr.symm ▸ hx : (0 : ℝ) ≤ (r : ℝ))
  let intPart : ℕ := ⌊x⌋₊
  have hint_le : (intPart : ℝ) ≤ x := Nat.floor_le hx
  have hx_lt : x < (intPart : ℝ) + 1 := Nat.lt_floor_add_one x
  let frac : ℚ := r - (intPart : ℚ)
  have hfrac_nonneg : 0 ≤ frac := by
    have : (0 : ℝ) ≤ (frac : ℝ) := by
      push_cast [frac]
      linarith
    exact_mod_cast this
  have hfrac_lt_one : frac < 1 := by
    have : (frac : ℝ) < (1 : ℝ) := by
      push_cast [frac]
      linarith
    exact_mod_cast this
  let b : ℕ := frac.den
  have hb : 0 < b := frac.den_pos
  have hnum_nonneg : 0 ≤ frac.num := Rat.num_nonneg.mpr hfrac_nonneg
  let r₀ : ℕ := frac.num.toNat
  have hr₀_eq : (r₀ : ℤ) = frac.num := Int.toNat_of_nonneg hnum_nonneg
  have hfrac_cast : (frac : ℝ) = (frac.num : ℝ) / (frac.den : ℝ) := by
    rw [Rat.cast_def]
  have hfrac_eq : (r₀ : ℝ) / (b : ℝ) = x - (intPart : ℝ) := by
    have h2 : (frac.num : ℝ) = (r₀ : ℝ) := by exact_mod_cast hr₀_eq.symm
    have h3 : (frac : ℝ) = x - (intPart : ℝ) := by
      push_cast [frac]
      linarith
    have hb_eq : (frac.den : ℝ) = (b : ℝ) := rfl
    rw [← h3, hfrac_cast, h2, hb_eq]
  have hr₀_lt_b : r₀ < b := by
    have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
    have hltR : (r₀ : ℝ) / (b : ℝ) < 1 := by
      rw [hfrac_eq]
      linarith
    have : (r₀ : ℝ) < (b : ℝ) := (div_lt_one hbR_pos).mp hltR
    exact_mod_cast this
  let d : ℕ → ℕ := qaryDigit q b r₀
  refine ⟨intPart, d, ?_, ?_⟩
  · -- IsCanonicalQaryExpansion
    have hq_pos : 0 < q := by omega
    have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have h_inv_lt : |(1 : ℝ) / (q : ℝ)| < 1 := by
      rw [abs_of_pos (by positivity)]
      exact (div_lt_one hqR_pos).mpr (by exact_mod_cast hq)
    have h_geom : Filter.Tendsto (fun N : ℕ => ((1 : ℝ) / (q : ℝ)) ^ N) Filter.atTop (nhds 0) :=
      geometric_sequence_tendsto_zero_of_abs_lt_one h_inv_lt
    have h_tendsto :
        Filter.Tendsto
          (fun N : ℕ => (intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1))
          Filter.atTop (nhds x) := by
      have h_err :
          ∀ N : ℕ,
            x - ((intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1)) =
              (qaryRem q b r₀ N : ℝ) / ((b : ℝ) * (q : ℝ) ^ N) := by
        intro N
        have := qary_partial_sum_error (q := q) (b := b) (r₀ := r₀) hq_pos hb N
        linarith
      have h_squeeze :
          Filter.Tendsto
            (fun N : ℕ => (qaryRem q b r₀ N : ℝ) / ((b : ℝ) * (q : ℝ) ^ N))
            Filter.atTop (nhds 0) := by
        refine squeeze_zero (fun N => by positivity) (fun N => ?_) h_geom
        have hr_le : (qaryRem q b r₀ N : ℝ) ≤ (b : ℝ) := by
          exact_mod_cast (le_of_lt (qaryRem_lt hb hr₀_lt_b N))
        have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
        have hpow_pos : (0 : ℝ) < (q : ℝ) ^ N := by positivity
        rw [one_div_pow]
        rw [div_le_div_iff₀ (mul_pos hbR_pos hpow_pos) hpow_pos]
        nlinarith
      have h_eq :
          (fun N : ℕ => (intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1)) =
          (fun N : ℕ => x - (qaryRem q b r₀ N : ℝ) / ((b : ℝ) * (q : ℝ) ^ N)) := by
        ext N
        linarith [h_err N]
      rw [h_eq]
      simpa using Filter.Tendsto.const_sub x h_squeeze
    refine ⟨?_, ?_, h_tendsto⟩
    · intro n
      exact qaryDigit_lt_of_pos hq_pos hb hr₀_lt_b n
    · rintro ⟨N, hN⟩
      have h_err_N :
          x - ((intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1)) =
            (qaryRem q b r₀ N : ℝ) / ((b : ℝ) * (q : ℝ) ^ N) := by
        have := qary_partial_sum_error (q := q) (b := b) (r₀ := r₀) hq_pos hb N
        linarith
      have h_sub :
          Filter.Tendsto
            (fun M : ℕ =>
              (intPart : ℝ) + ∑ n ∈ Finset.range (N + M), (d n : ℝ) / (q : ℝ) ^ (n + 1))
            Filter.atTop (nhds x) :=
        h_tendsto.comp (Filter.tendsto_atTop.mpr fun K =>
          Filter.eventually_atTop.mpr ⟨K, fun M hM => by omega⟩)
      have h_tail_lim :
          Filter.Tendsto
            (fun M : ℕ =>
              (1 / (q : ℝ) ^ N) * (1 - (1 / (q : ℝ)) ^ M))
            Filter.atTop (nhds (1 / (q : ℝ) ^ N)) := by
        have h1 : Filter.Tendsto (fun M : ℕ => 1 - (1 / (q : ℝ)) ^ M) Filter.atTop (nhds (1 - 0)) :=
          Filter.Tendsto.const_sub 1 h_geom
        simpa using h1.const_mul (1 / (q : ℝ) ^ N)
      have h_sub_eq :
          ∀ M : ℕ,
            (intPart : ℝ) + ∑ n ∈ Finset.range (N + M), (d n : ℝ) / (q : ℝ) ^ (n + 1) =
              ((intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1)) +
              (1 / (q : ℝ) ^ N) * (1 - (1 / (q : ℝ)) ^ M) := by
        intro M
        rw [Finset.sum_range_add, add_assoc]
        congr 1
        congr 1
        rw [← geom_tail_sum hq M, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [hN (N + m) (Nat.le_add_right N m)]
        rw [show N + m + 1 = N + (m + 1) by omega, pow_add]
        field_simp
      have h_lim_eq :
          x = ((intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1)) +
              1 / (q : ℝ) ^ N := by
        have h_rhs :
            Filter.Tendsto
              (fun M : ℕ =>
                ((intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1)) +
                (1 / (q : ℝ) ^ N) * (1 - (1 / (q : ℝ)) ^ M))
              Filter.atTop
              (nhds (((intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1)) +
                1 / (q : ℝ) ^ N)) :=
          h_tail_lim.const_add _
        have h_eq_fun :
            (fun M : ℕ =>
              (intPart : ℝ) + ∑ n ∈ Finset.range (N + M), (d n : ℝ) / (q : ℝ) ^ (n + 1)) =
            (fun M : ℕ =>
              ((intPart : ℝ) + ∑ n ∈ Finset.range N, (d n : ℝ) / (q : ℝ) ^ (n + 1)) +
              (1 / (q : ℝ) ^ N) * (1 - (1 / (q : ℝ)) ^ M)) := by
          ext M; exact h_sub_eq M
        rw [h_eq_fun] at h_sub
        exact tendsto_nhds_unique h_sub h_rhs
      have h_rem_eq :
          (qaryRem q b r₀ N : ℝ) / ((b : ℝ) * (q : ℝ) ^ N) = 1 / (q : ℝ) ^ N := by
        linarith
      have h_pow_ne : (q : ℝ) ^ N ≠ 0 := by positivity
      have hbR_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h_rb : (qaryRem q b r₀ N : ℝ) = (b : ℝ) := by
        field_simp [h_pow_ne, hbR_ne] at h_rem_eq
        linarith
      have h_rb_nat : qaryRem q b r₀ N = b := by exact_mod_cast h_rb
      exact (ne_of_lt (qaryRem_lt hb hr₀_lt_b N)) h_rb_nat
  · -- IsEventuallyPeriodic via Pigeonhole Principle
    let f : Fin (b + 1) → Fin b := fun i => ⟨qaryRem q b r₀ i.val, qaryRem_lt hb hr₀_lt_b i.val⟩
    rcases pigeonhole_principle hb le_rfl f with ⟨i, j, hij, hfeq⟩
    have hval_ne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hrem_eq : qaryRem q b r₀ i.val = qaryRem q b r₀ j.val := congrArg Fin.val hfeq
    obtain ⟨k, p, hp, hkp_eq⟩ : ∃ k p : ℕ, 1 ≤ p ∧ qaryRem q b r₀ k = qaryRem q b r₀ (k + p) := by
      rcases lt_or_gt_of_ne hval_ne with hlt | hgt
      · refine ⟨i.val, j.val - i.val, by omega, ?_⟩
        rw [show i.val + (j.val - i.val) = j.val by omega]
        exact hrem_eq
      · refine ⟨j.val, i.val - j.val, by omega, ?_⟩
        rw [show j.val + (i.val - j.val) = i.val by omega]
        exact hrem_eq.symm
    have hrem_per : ∀ m : ℕ, qaryRem q b r₀ (k + m + p) = qaryRem q b r₀ (k + m) := by
      intro m
      induction m with
      | zero =>
        simpa using hkp_eq.symm
      | succ m ih =>
        rw [show k + (m + 1) + p = (k + m + p) + 1 by omega,
            show k + (m + 1) = (k + m) + 1 by omega]
        change (q * qaryRem q b r₀ (k + m + p)) % b = (q * qaryRem q b r₀ (k + m)) % b
        rw [ih]
    refine ⟨k, p, hp, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    change qaryDigit q b r₀ (k + m + p) = qaryDigit q b r₀ (k + m)
    unfold qaryDigit
    rw [hrem_per m]

/--
Proposition 2: Any non-negative real number `x` with an eventually periodic
canonical `q`-ary expansion (in base `q ≥ 2`) is rational.
-/
theorem rational_of_qary_eventually_periodic {q : ℕ} (hq : 2 ≤ q) {x : ℝ}
    {intPart : ℕ} {d : ℕ → ℕ}
    (hexp : IsCanonicalQaryExpansion q x intPart d)
    (hper : IsEventuallyPeriodic d) :
    ∃ r : ℚ, (r : ℝ) = x := by
  rcases hper with ⟨k, p, hp, hper_eq⟩
  rcases hexp with ⟨_, _, h_tendsto⟩
  let A : ℝ := (intPart : ℝ) * (q : ℝ) ^ k + ∑ n ∈ Finset.range k, (d n : ℝ) * (q : ℝ) ^ (k - 1 - n)
  let D : ℝ := ∑ j ∈ Finset.range p, (d (k + j) : ℝ) * (q : ℝ) ^ (p - 1 - j)
  have hA_rat : ∃ a : ℚ, (a : ℝ) = A := by
    refine ⟨(intPart : ℚ) * (q : ℚ) ^ k + ∑ n ∈ Finset.range k, (d n : ℚ) * (q : ℚ) ^ (k - 1 - n), ?_⟩
    push_cast
    rfl
  have hD_rat : ∃ c : ℚ, (c : ℝ) = D := by
    refine ⟨∑ j ∈ Finset.range p, (d (k + j) : ℚ) * (q : ℚ) ^ (p - 1 - j), ?_⟩
    push_cast
    rfl
  have hqR_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqR_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR_pos
  have hqp_gt_one : (1 : ℝ) < (q : ℝ) ^ p := by
    have hq_gt_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    exact one_lt_pow₀ hq_gt_one (by omega)
  have hqp_sub_ne : (q : ℝ) ^ p - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hqp_gt_one)
  have h_pref :
      (intPart : ℝ) + ∑ n ∈ Finset.range k, (d n : ℝ) / (q : ℝ) ^ (n + 1) =
        A / (q : ℝ) ^ k := by
    have hsum :
        ∑ n ∈ Finset.range k, (d n : ℝ) / (q : ℝ) ^ (n + 1) =
          (∑ n ∈ Finset.range k, (d n : ℝ) * (q : ℝ) ^ (k - 1 - n)) / (q : ℝ) ^ k := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_lt : n < k := Finset.mem_range.mp hn
      have hpow : (q : ℝ) ^ k = (q : ℝ) ^ (n + 1) * (q : ℝ) ^ (k - 1 - n) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow]
      field_simp [hqR_ne]
    rw [hsum]
    dsimp [A]
    field_simp [hqR_ne]
  have h_block : ∀ i : ℕ,
      ∑ j ∈ Finset.range p, (d (k + i * p + j) : ℝ) / (q : ℝ) ^ (k + i * p + j + 1) =
        D / ((q : ℝ) ^ k * ((q : ℝ) ^ p) ^ (i + 1)) := by
    intro i
    have hd_shift : ∀ j : ℕ, d (k + i * p + j) = d (k + j) := by
      intro j
      induction i with
      | zero => simp
      | succ i ih =>
        have : k + (i + 1) * p + j = (k + i * p + j) + p := by ring
        rw [this, hper_eq (k + i * p + j) (by omega), ih]
    rw [show D / ((q : ℝ) ^ k * ((q : ℝ) ^ p) ^ (i + 1)) =
        (∑ j ∈ Finset.range p, (d (k + j) : ℝ) * (q : ℝ) ^ (p - 1 - j)) /
          ((q : ℝ) ^ k * ((q : ℝ) ^ p) ^ (i + 1)) from rfl, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < p := Finset.mem_range.mp hj
    rw [hd_shift j]
    have hpow :
        (q : ℝ) ^ k * ((q : ℝ) ^ p) ^ (i + 1) =
          (q : ℝ) ^ (k + i * p + j + 1) * (q : ℝ) ^ (p - 1 - j) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      have : p * (i + 1) = i * p + p := by ring
      omega
    rw [hpow]
    field_simp [hqR_ne]
  have h_subseq_eq : ∀ m : ℕ,
      (intPart : ℝ) + ∑ n ∈ Finset.range (k + m * p), (d n : ℝ) / (q : ℝ) ^ (n + 1) =
        A / (q : ℝ) ^ k +
          (D / (q : ℝ) ^ k) * ∑ i ∈ Finset.range m, (1 / (q : ℝ) ^ p) ^ (i + 1) := by
    intro m
    induction m with
    | zero =>
      simp [h_pref]
    | succ m ih =>
      have hsplit : k + (m + 1) * p = (k + m * p) + p := by ring
      rw [hsplit, Finset.sum_range_add, ← add_assoc, ih, Finset.sum_range_succ, mul_add, add_assoc]
      congr 1
      rw [h_block m, one_div_pow]
      field_simp [hqR_ne]
  have h_geom_sum : ∀ m : ℕ,
      ∑ i ∈ Finset.range m, (1 / (q : ℝ) ^ p) ^ (i + 1) =
        (1 - (1 / (q : ℝ) ^ p) ^ m) / ((q : ℝ) ^ p - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      field_simp [hqR_ne, hqp_sub_ne]
      ring
  have h_inv_lt : |(1 : ℝ) / (q : ℝ) ^ p| < 1 := by
    rw [abs_of_pos (by positivity)]
    exact (div_lt_one (by positivity)).mpr hqp_gt_one
  have h_pow_zero :
      Filter.Tendsto (fun m : ℕ => (1 / (q : ℝ) ^ p) ^ m) Filter.atTop (nhds 0) :=
    geometric_sequence_tendsto_zero_of_abs_lt_one h_inv_lt
  have h_rhs_lim :
      Filter.Tendsto
        (fun m : ℕ =>
          A / (q : ℝ) ^ k +
            (D / (q : ℝ) ^ k) * ((1 - (1 / (q : ℝ) ^ p) ^ m) / ((q : ℝ) ^ p - 1)))
        Filter.atTop
        (nhds (A / (q : ℝ) ^ k + (D / (q : ℝ) ^ k) * (1 / ((q : ℝ) ^ p - 1)))) := by
    have h1 :
        Filter.Tendsto (fun m : ℕ => (1 - (1 / (q : ℝ) ^ p) ^ m) / ((q : ℝ) ^ p - 1))
          Filter.atTop (nhds ((1 - 0) / ((q : ℝ) ^ p - 1))) :=
      (Filter.Tendsto.const_sub 1 h_pow_zero).div_const _
    have h2 :
        Filter.Tendsto
          (fun m : ℕ => (D / (q : ℝ) ^ k) * ((1 - (1 / (q : ℝ) ^ p) ^ m) / ((q : ℝ) ^ p - 1)))
          Filter.atTop (nhds ((D / (q : ℝ) ^ k) * (1 / ((q : ℝ) ^ p - 1)))) := by
      simpa using h1.const_mul (D / (q : ℝ) ^ k)
    exact h2.const_add _
  have h_idx_top : Filter.Tendsto (fun m : ℕ => k + m * p) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop.mpr fun N => ?_
    refine Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩
    calc N ≤ m := hm
      _ ≤ m * p := Nat.le_mul_of_pos_right m (by omega)
      _ ≤ k + m * p := Nat.le_add_left _ _
  have h_lhs_lim :
      Filter.Tendsto
        (fun m : ℕ =>
          (intPart : ℝ) + ∑ n ∈ Finset.range (k + m * p), (d n : ℝ) / (q : ℝ) ^ (n + 1))
        Filter.atTop (nhds x) :=
    h_tendsto.comp h_idx_top
  have h_fun_eq :
      (fun m : ℕ =>
        (intPart : ℝ) + ∑ n ∈ Finset.range (k + m * p), (d n : ℝ) / (q : ℝ) ^ (n + 1)) =
      (fun m : ℕ =>
        A / (q : ℝ) ^ k +
          (D / (q : ℝ) ^ k) * ((1 - (1 / (q : ℝ) ^ p) ^ m) / ((q : ℝ) ^ p - 1))) := by
    ext m
    rw [h_subseq_eq m, h_geom_sum m]
  rw [h_fun_eq] at h_lhs_lim
  have hx_eq : x = A / (q : ℝ) ^ k + (D / (q : ℝ) ^ k) * (1 / ((q : ℝ) ^ p - 1)) :=
    tendsto_nhds_unique h_lhs_lim h_rhs_lim
  rcases hA_rat with ⟨a, ha⟩
  rcases hD_rat with ⟨c, hc⟩
  refine ⟨a / (q : ℚ) ^ k + (c / (q : ℚ) ^ k) * (1 / ((q : ℚ) ^ p - 1)), ?_⟩
  push_cast
  rw [ha, hc, hx_eq]

-- Zone 5: Primary Target Theorem

/--
Theorem (Periodicity of Rational `q`-ary Expansions): For any base `q ≥ 2` and real
number `x : ℝ`, `x` is rational if and only if its canonical `q`-ary expansion
(for `|x|` by signed magnitude) is eventually periodic.
-/
theorem qary_representation_theorem (q : ℕ) (hq : 2 ≤ q) (x : ℝ) :
    (∃ r : ℚ, (r : ℝ) = x) ↔
      ∃ (intPart : ℕ) (d : ℕ → ℕ),
        IsCanonicalQaryExpansion q |x| intPart d ∧ IsEventuallyPeriodic d := by
  constructor
  · intro hrat
    have hrat_abs : ∃ r : ℚ, (r : ℝ) = |x| := by
      rcases hrat with ⟨r, hr⟩
      exact ⟨|r|, by push_cast; rw [hr]⟩
    exact qary_expansion_of_nonneg_rational hq (abs_nonneg x) hrat_abs
  · rintro ⟨intPart, d, hexp, hper⟩
    rcases rational_of_qary_eventually_periodic hq hexp hper with ⟨r, hr⟩
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx] at hr
      exact ⟨r, hr⟩
    · push Not at hx
      rw [abs_of_neg hx] at hr
      exact ⟨-r, by push_cast; linarith⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Non-vacuity witness: `x = 1 / 3` in base `q = 10` has an eventually periodic
canonical `10`-ary expansion (repeating `3`s).
-/
lemma qary_representation_theorem_witness :
    ∃ (intPart : ℕ) (d : ℕ → ℕ),
      IsCanonicalQaryExpansion 10 (1 / 3 : ℝ) intPart d ∧ IsEventuallyPeriodic d := by
  have h := (qary_representation_theorem 10 (by omega) (1 / 3 : ℝ)).mp
    ⟨1 / 3, by norm_num⟩
  simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] using h

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.qary_representation_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qary_representation_theorem

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.qary_representation_theorem_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qary_representation_theorem_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
