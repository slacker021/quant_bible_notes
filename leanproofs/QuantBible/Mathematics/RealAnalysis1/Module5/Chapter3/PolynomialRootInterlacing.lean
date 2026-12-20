/-
Copyright (c) 2026 Quant Bible. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial Root Interlacing and Multiplicity Reduction

Formalization of `[[Proof of Polynomial Root Interlacing and Multiplicity Reduction]]`.

## Main Results
- **Proposition 1 (`odd_sum_multiplicity_derivative_between_consecutive_roots`)**:
  Between any two consecutive real roots $x_1 < x_2$ of a real polynomial $P$,
  the total number of real roots of $P'$ in $(x_1, x_2)$ counted with algebraic
  multiplicity is odd (and hence at least one such root exists).
- **Proposition 2 (`rootMultiplicity_derivative_eq_sub_one`)**:
  If $x_0 \in \mathbb{R}$ is a root of $P$ of multiplicity $m \ge 2$, then $x_0$
  is a root of $P'$ of multiplicity exactly $m - 1$.
- **Proposition 3 (`distinct_real_roots_interlace`)**:
  If $P \in \mathbb{R}[x]$ has degree $d \ge 1$ and $d$ distinct real roots
  $x_0 < x_1 < \dots < x_{d-1}$, then $P'$ has $d - 1$ distinct simple real roots
  $\xi_0 < \xi_1 < \dots < \xi_{d-2}$ strictly interlacing the roots of $P$, and
  these account for all roots of $P'$.
-/

namespace QuantBible.RealAnalysis1.Module5.Chapter3.PolynomialRootInterlacing

open Polynomial Set Finset

/-! ## Zone 1: Auxiliary Parity Lemma for Polynomial Roots -/

/-- For a real polynomial `R` non-vanishing at `a < b`, the product `R(a) * R(b)` is
strictly negative if and only if the number of real roots of `R` in `(a, b)`, counted
with algebraic multiplicity, is odd. -/
lemma eval_mul_neg_iff_odd_card_roots_Ioo {R : Polynomial ℝ} {a b : ℝ}
    (hab : a < b) (ha : R.eval a ≠ 0) (hb : R.eval b ≠ 0) :
    R.eval a * R.eval b < 0 ↔ Odd ((R.roots.filter (fun ξ => a < ξ ∧ ξ < b)).card) := by
  induction hdeg : R.natDegree using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    have hR : R ≠ 0 := by
      intro h0
      rw [h0, eval_zero] at ha
      exact ha rfl
    by_cases hex : ∃ ξ, a < ξ ∧ ξ < b ∧ R.IsRoot ξ
    · obtain ⟨ξ, haξ, hξb, hroot⟩ := hex
      obtain ⟨Q, hRQ⟩ := dvd_iff_isRoot.mpr hroot
      have hQ : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hRQ
        exact hR hRQ
      have hQa : Q.eval a ≠ 0 := by
        intro h0
        apply ha
        rw [hRQ, eval_mul, h0, mul_zero]
      have hQb : Q.eval b ≠ 0 := by
        intro h0
        apply hb
        rw [hRQ, eval_mul, h0, mul_zero]
      have hQdeg : Q.natDegree < n := by
        have h1 : R.natDegree = (X - C ξ).natDegree + Q.natDegree := by
          rw [hRQ, natDegree_mul (X_sub_C_ne_zero ξ) hQ]
        rw [natDegree_X_sub_C] at h1
        omega
      have hih := ih Q.natDegree hQdeg hQa hQb rfl
      have hroots : R.roots = ξ ::ₘ Q.roots := by
        rw [hRQ, roots_mul (mul_ne_zero (X_sub_C_ne_zero ξ) hQ), roots_X_sub_C,
          Multiset.singleton_add]
      have hcard : (R.roots.filter (fun x => a < x ∧ x < b)).card =
          (Q.roots.filter (fun x => a < x ∧ x < b)).card + 1 := by
        rw [hroots, Multiset.filter_cons_of_pos _ ⟨haξ, hξb⟩, Multiset.card_cons]
      have hsign : (a - ξ) * (b - ξ) < 0 := by nlinarith
      have hprod : R.eval a * R.eval b = ((a - ξ) * (b - ξ)) * (Q.eval a * Q.eval b) := by
        rw [hRQ]
        simp only [eval_mul, eval_sub, eval_X, eval_C]
        ring
      rw [hcard, Nat.odd_add_one, ← hih, hprod]
      constructor
      · intro hlt hQlt
        have : 0 < ((a - ξ) * (b - ξ)) * (Q.eval a * Q.eval b) :=
          mul_pos_of_neg_of_neg hsign hQlt
        linarith
      · intro hnot
        have hQpos : 0 < Q.eval a * Q.eval b :=
          lt_of_le_of_ne (not_lt.mp hnot) (Ne.symm (mul_ne_zero hQa hQb))
        exact mul_neg_of_neg_of_pos hsign hQpos
    · push Not at hex
      have hfilt : R.roots.filter (fun x => a < x ∧ x < b) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro ξ hξ ⟨haξ, hξb⟩
        exact hex ξ haξ hξb ((mem_roots hR).mp hξ)
      rw [hfilt, Multiset.card_zero]
      constructor
      · intro hlt
        exfalso
        have hcont : ContinuousOn (fun x => R.eval x) (Icc a b) := R.continuous.continuousOn
        rcases lt_or_gt_of_ne ha with hna | hpa
        · have hpb : 0 < R.eval b := by nlinarith
          have hmem : (0 : ℝ) ∈ Icc (R.eval a) (R.eval b) := ⟨le_of_lt hna, le_of_lt hpb⟩
          obtain ⟨ξ, hξIcc, hξ0⟩ := intermediate_value_Icc hab.le hcont hmem
          have hξa : a < ξ := lt_of_le_of_ne hξIcc.1 (by rintro rfl; exact ha hξ0)
          have hξb : ξ < b := lt_of_le_of_ne hξIcc.2 (by rintro rfl; exact hb hξ0)
          exact hex ξ hξa hξb hξ0
        · have hnb : R.eval b < 0 := by nlinarith
          have hmem : (0 : ℝ) ∈ Icc (R.eval b) (R.eval a) := ⟨le_of_lt hnb, le_of_lt hpa⟩
          obtain ⟨ξ, hξIcc, hξ0⟩ := intermediate_value_Icc' hab.le hcont hmem
          have hξa : a < ξ := lt_of_le_of_ne hξIcc.1 (by rintro rfl; exact ha hξ0)
          have hξb : ξ < b := lt_of_le_of_ne hξIcc.2 (by rintro rfl; exact hb hξ0)
          exact hex ξ hξa hξb hξ0
      · intro hodd
        exact absurd hodd (by decide)

/-! ## Zone 2: Local Sign of Derivative at Consecutive Roots -/

/-- If `P` is positive on `(x₁, x₂)` with `P(x₁) = 0`, then `P'` is strictly positive
on some right-sided neighborhood `(x₁, x₁ + δ)`. -/
private lemma deriv_pos_right_of_root {P : Polynomial ℝ} {x₁ x₂ : ℝ}
    (h₁₂ : x₁ < x₂) (hP₁ : P.IsRoot x₁) (hpos : ∀ x ∈ Ioo x₁ x₂, 0 < P.eval x) :
    ∃ δ > 0, x₁ + δ ≤ x₂ ∧ ∀ x ∈ Ioo x₁ (x₁ + δ), 0 < P.derivative.eval x := by
  have hP : P ≠ 0 := by
    intro h0
    have hmid : (x₁ + x₂) / 2 ∈ Ioo x₁ x₂ := ⟨by linarith, by linarith⟩
    have := hpos _ hmid
    rw [h0, eval_zero] at this
    exact lt_irrefl 0 this
  let m := P.rootMultiplicity x₁
  have hm : 1 ≤ m := by
    exact (rootMultiplicity_pos hP).mpr hP₁
  have hdvd : (X - C x₁) ^ m ∣ P := pow_rootMultiplicity_dvd P x₁
  obtain ⟨Q, hPQ⟩ := hdvd
  have hQx₁_ne : Q.eval x₁ ≠ 0 := by
    intro h0
    have hndvd : ¬ (X - C x₁) ^ (m + 1) ∣ P := by
      intro hd
      have hle : m + 1 ≤ P.rootMultiplicity x₁ :=
        (le_rootMultiplicity_iff hP).mpr hd
      omega
    apply hndvd
    obtain ⟨Q', hQQ'⟩ := dvd_iff_isRoot.mpr h0
    exact ⟨Q', by rw [hPQ, hQQ']; ring⟩
  have hQpos_Ioo : ∀ x ∈ Ioo x₁ x₂, 0 < Q.eval x := by
    intro x hx
    have hpx : 0 < P.eval x := hpos x hx
    have hfac : 0 < (x - x₁) ^ m := pow_pos (sub_pos.mpr hx.1) m
    rw [hPQ, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hpx
    exact pos_of_mul_pos_right hpx (le_of_lt hfac)
  have hQx₁_nonneg : 0 ≤ Q.eval x₁ := by
    by_contra hlt
    push Not at hlt
    have hcont : ContinuousAt (fun x => Q.eval x) x₁ := Q.continuous.continuousAt
    have hmem : ∀ᶠ x in nhds x₁, Q.eval x < 0 := hcont.eventually (gt_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hmem
    obtain ⟨ε, hε, hball⟩ := hmem
    let x := x₁ + min (ε / 2) ((x₂ - x₁) / 2)
    have hx_Ioo : x ∈ Ioo x₁ x₂ := by
      constructor
      · dsimp [x]; linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr h₁₂))]
      · dsimp [x]; linarith [min_le_right (ε / 2) ((x₂ - x₁) / 2)]
    have hx_dist : dist x x₁ < ε := by
      rw [Real.dist_eq]
      dsimp [x]
      have hmin_pos : 0 < min (ε / 2) ((x₂ - x₁) / 2) :=
        lt_min (half_pos hε) (half_pos (sub_pos.mpr h₁₂))
      rw [show x₁ + min (ε / 2) ((x₂ - x₁) / 2) - x₁ = min (ε / 2) ((x₂ - x₁) / 2) by ring,
        abs_of_pos hmin_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    linarith [hQpos_Ioo x hx_Ioo, hball hx_dist]
  have hQx₁_pos : 0 < Q.eval x₁ := lt_of_le_of_ne hQx₁_nonneg (Ne.symm hQx₁_ne)
  let H : Polynomial ℝ := C (m : ℝ) * Q + (X - C x₁) * Q.derivative
  have hderiv : P.derivative = (X - C x₁) ^ (m - 1) * H := by
    rw [hPQ, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one]
    have hpow : (X - C x₁) ^ m = (X - C x₁) ^ (m - 1) * (X - C x₁) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow]
    dsimp [H]
    ring
  have hHx₁_pos : 0 < H.eval x₁ := by
    dsimp [H]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) hQx₁_pos
  have hcont : ContinuousAt (fun x => H.eval x) x₁ := H.continuous.continuousAt
  have hmem : ∀ᶠ x in nhds x₁, 0 < H.eval x := hcont.eventually (lt_mem_nhds hHx₁_pos)
  rw [Metric.eventually_nhds_iff] at hmem
  obtain ⟨ε, hε, hball⟩ := hmem
  refine ⟨min ε (x₂ - x₁), lt_min hε (sub_pos.mpr h₁₂), ?_, ?_⟩
  · linarith [min_le_right ε (x₂ - x₁)]
  · intro x hx
    have hx_dist : dist x x₁ < ε := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      exact lt_of_lt_of_le (by linarith [hx.2]) (min_le_left ε (x₂ - x₁))
    have hHx : 0 < H.eval x := hball hx_dist
    rw [hderiv, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
    exact mul_pos (pow_pos (sub_pos.mpr hx.1) (m - 1)) hHx

/-- If `P` is positive on `(x₁, x₂)` with `P(x₂) = 0`, then `P'` is strictly negative
on some left-sided neighborhood `(x₂ - δ, x₂)`. -/
private lemma deriv_neg_left_of_root {P : Polynomial ℝ} {x₁ x₂ : ℝ}
    (h₁₂ : x₁ < x₂) (hP₂ : P.IsRoot x₂) (hpos : ∀ x ∈ Ioo x₁ x₂, 0 < P.eval x) :
    ∃ δ > 0, x₁ ≤ x₂ - δ ∧ ∀ x ∈ Ioo (x₂ - δ) x₂, P.derivative.eval x < 0 := by
  let R : Polynomial ℝ := P.comp (-X)
  have hneg : -x₂ < -x₁ := by linarith
  have hR1 : R.IsRoot (-x₂) := by
    dsimp [R]; rw [IsRoot, eval_comp, eval_neg, eval_X, neg_neg]; exact hP₂
  have hRpos : ∀ y ∈ Ioo (-x₂) (-x₁), 0 < R.eval y := by
    intro y hy
    dsimp [R]
    rw [eval_comp, eval_neg, eval_X]
    exact hpos (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
  obtain ⟨δ, hδ, hle, hderiv_pos⟩ := deriv_pos_right_of_root hneg hR1 hRpos
  refine ⟨δ, hδ, by linarith, ?_⟩
  intro x hx
  have hcomp : R.derivative.eval (-x) = -P.derivative.eval x := by
    dsimp [R]
    rw [derivative_comp, derivative_neg, derivative_X, eval_mul, eval_comp]
    simp
  have := hderiv_pos (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  linarith

/-! ## Zone 3: Proposition 1 — Odd Multiplicity Sum Between Consecutive Roots -/

/-- **Proposition 1**: If $x_1 < x_2$ are consecutive real roots of a real polynomial $P$
(so $P(x_1) = P(x_2) = 0$ and $P(x) \neq 0$ for all $x \in (x_1, x_2)$), then the total
number of real roots of $P'$ in $(x_1, x_2)$, counted with algebraic multiplicity, is odd. -/
theorem odd_sum_multiplicity_derivative_between_consecutive_roots {P : Polynomial ℝ}
    {x₁ x₂ : ℝ} (h₁₂ : x₁ < x₂) (hP₁ : P.IsRoot x₁) (hP₂ : P.IsRoot x₂)
    (hNoRoot : ∀ x ∈ Ioo x₁ x₂, P.eval x ≠ 0) :
    Odd ((P.derivative.roots.filter (fun ξ => x₁ < ξ ∧ ξ < x₂)).card) := by
  have hsign : (∀ x ∈ Ioo x₁ x₂, 0 < P.eval x) ∨ (∀ x ∈ Ioo x₁ x₂, P.eval x < 0) := by
    by_contra h
    push Not at h
    obtain ⟨⟨u, hu, hun⟩, ⟨v, hv, hvp⟩⟩ := h
    have hu_lt : P.eval u < 0 := lt_of_le_of_ne hun (hNoRoot u hu)
    have hv_gt : 0 < P.eval v := lt_of_le_of_ne hvp (Ne.symm (hNoRoot v hv))
    rcases lt_trichotomy u v with huv | rfl | hvu
    · have hcont : ContinuousOn (fun x => P.eval x) (Icc u v) := P.continuous.continuousOn
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc huv.le hcont ⟨hu_lt.le, hv_gt.le⟩
      exact hNoRoot w ⟨lt_of_lt_of_le hu.1 hw.1, lt_of_le_of_lt hw.2 hv.2⟩ hw0
    · linarith
    · have hcont : ContinuousOn (fun x => P.eval x) (Icc v u) := P.continuous.continuousOn
      obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc' hvu.le hcont ⟨hu_lt.le, hv_gt.le⟩
      exact hNoRoot w ⟨lt_of_lt_of_le hv.1 hw.1, lt_of_le_of_lt hw.2 hu.2⟩ hw0
  have hpos_case : ∀ (Q : Polynomial ℝ), Q.IsRoot x₁ → Q.IsRoot x₂ →
      (∀ x ∈ Ioo x₁ x₂, 0 < Q.eval x) →
      Odd ((Q.derivative.roots.filter (fun ξ => x₁ < ξ ∧ ξ < x₂)).card) := by
    intro Q hQ₁ hQ₂ hQpos
    obtain ⟨δ₁, hδ₁, hle₁, hpos_deriv⟩ := deriv_pos_right_of_root h₁₂ hQ₁ hQpos
    obtain ⟨δ₂, hδ₂, hle₂, hneg_deriv⟩ := deriv_neg_left_of_root h₁₂ hQ₂ hQpos
    let a := x₁ + min (δ₁ / 2) ((x₂ - x₁) / 3)
    let b := x₂ - min (δ₂ / 2) ((x₂ - x₁) / 3)
    have hmin1_pos : 0 < min (δ₁ / 2) ((x₂ - x₁) / 3) :=
      lt_min (half_pos hδ₁) (by linarith)
    have hmin2_pos : 0 < min (δ₂ / 2) ((x₂ - x₁) / 3) :=
      lt_min (half_pos hδ₂) (by linarith)
    have ha_Ioo : a ∈ Ioo x₁ (x₁ + δ₁) := by
      constructor
      · dsimp [a]; linarith
      · dsimp [a]; linarith [min_le_left (δ₁ / 2) ((x₂ - x₁) / 3)]
    have hb_Ioo : b ∈ Ioo (x₂ - δ₂) x₂ := by
      constructor
      · dsimp [b]; linarith [min_le_left (δ₂ / 2) ((x₂ - x₁) / 3)]
      · dsimp [b]; linarith
    have hab : a < b := by
      dsimp [a, b]
      linarith [min_le_right (δ₁ / 2) ((x₂ - x₁) / 3), min_le_right (δ₂ / 2) ((x₂ - x₁) / 3)]
    have hQa_pos : 0 < Q.derivative.eval a := hpos_deriv a ha_Ioo
    have hQb_neg : Q.derivative.eval b < 0 := hneg_deriv b hb_Ioo
    have hfilt_eq : Q.derivative.roots.filter (fun ξ => x₁ < ξ ∧ ξ < x₂) =
        Q.derivative.roots.filter (fun ξ => a < ξ ∧ ξ < b) := by
      apply Multiset.filter_congr
      intro ξ hξ
      have hroot : Q.derivative.IsRoot ξ := (mem_roots (by
        intro h0; rw [h0, eval_zero] at hQa_pos; exact lt_irrefl 0 hQa_pos)).mp hξ
      constructor
      · intro ⟨h1, h2⟩
        constructor
        · by_contra hle
          push Not at hle
          have hpos' := hpos_deriv ξ ⟨h1, lt_of_le_of_lt hle ha_Ioo.2⟩
          rw [IsRoot.eq_zero hroot] at hpos'
          exact lt_irrefl 0 hpos'
        · by_contra hge
          push Not at hge
          have hneg' := hneg_deriv ξ ⟨lt_of_lt_of_le hb_Ioo.1 hge, h2⟩
          rw [IsRoot.eq_zero hroot] at hneg'
          exact lt_irrefl 0 hneg'
      · intro ⟨h1, h2⟩
        exact ⟨lt_trans ha_Ioo.1 h1, lt_trans h2 hb_Ioo.2⟩
    rw [hfilt_eq]
    exact (eval_mul_neg_iff_odd_card_roots_Ioo hab hQa_pos.ne' hQb_neg.ne).mp
      (mul_neg_of_pos_of_neg hQa_pos hQb_neg)
  rcases hsign with hpos | hneg
  · exact hpos_case P hP₁ hP₂ hpos
  · have h := hpos_case (-P) (by simpa using hP₁) (by simpa using hP₂)
      (fun x hx => by simpa using hneg x hx)
    rwa [derivative_neg, roots_neg] at h

/-- Corollary of Proposition 1: between two consecutive real roots of $P$, there exists
at least one real root of $P'$. -/
theorem exists_root_derivative_between_consecutive_roots {P : Polynomial ℝ}
    {x₁ x₂ : ℝ} (h₁₂ : x₁ < x₂) (hP₁ : P.IsRoot x₁) (hP₂ : P.IsRoot x₂)
    (hNoRoot : ∀ x ∈ Ioo x₁ x₂, P.eval x ≠ 0) :
    ∃ ξ ∈ Ioo x₁ x₂, P.derivative.IsRoot ξ := by
  have hodd := odd_sum_multiplicity_derivative_between_consecutive_roots h₁₂ hP₁ hP₂ hNoRoot
  have hpos : 0 < (P.derivative.roots.filter (fun ξ => x₁ < ξ ∧ ξ < x₂)).card := by
    obtain ⟨k, hk⟩ := hodd; omega
  obtain ⟨ξ, hξ⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
  rw [Multiset.mem_filter] at hξ
  have hP' : P.derivative ≠ 0 := by
    intro h0
    rw [h0, roots_zero] at hξ
    simp at hξ
  exact ⟨ξ, hξ.2, (mem_roots hP').mp hξ.1⟩

/-! ## Zone 4: Proposition 2 — Multiplicity Reduction Under Differentiation -/

/-- **Proposition 2**: If $x_0 \in \mathbb{R}$ is a root of a nonzero real polynomial $P$
of multiplicity $m \ge 2$, then $x_0$ is a root of $P'$ of multiplicity exactly $m - 1$. -/
theorem rootMultiplicity_derivative_eq_sub_one {P : Polynomial ℝ} (hP : P ≠ 0)
    {x₀ : ℝ} (hm : 2 ≤ P.rootMultiplicity x₀) :
    P.derivative.rootMultiplicity x₀ = P.rootMultiplicity x₀ - 1 := by
  set m := P.rootMultiplicity x₀
  obtain ⟨Q, hPQ⟩ := pow_rootMultiplicity_dvd P x₀
  have hQx₀ : Q.eval x₀ ≠ 0 := by
    intro h0
    have hndvd : ¬ (X - C x₀) ^ (m + 1) ∣ P := by
      intro hd
      have hle : m + 1 ≤ P.rootMultiplicity x₀ := (le_rootMultiplicity_iff hP).mpr hd
      omega
    apply hndvd
    obtain ⟨Q', hQQ'⟩ := dvd_iff_isRoot.mpr h0
    exact ⟨Q', by rw [hPQ, hQQ']; ring⟩
  let H : Polynomial ℝ := C (m : ℝ) * Q + (X - C x₀) * Q.derivative
  have hderiv : P.derivative = (X - C x₀) ^ (m - 1) * H := by
    rw [hPQ, derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
      sub_zero, mul_one]
    have hpow : (X - C x₀) ^ m = (X - C x₀) ^ (m - 1) * (X - C x₀) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
    rw [hpow]
    dsimp [H]
    ring
  have hHx₀ : H.eval x₀ ≠ 0 := by
    dsimp [H]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hQx₀
  have hH_ne : H ≠ 0 := by
    intro h0; rw [h0, eval_zero] at hHx₀; exact hHx₀ rfl
  have hP'_ne : P.derivative ≠ 0 := by
    rw [hderiv]
    exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x₀)) hH_ne
  rw [hderiv, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x₀)) hH_ne),
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hHx₀, add_zero]

/-! ## Zone 5: Proposition 3 — Strict Interlacing for Distinct Real Roots -/

/-- **Proposition 3**: Let $P \in \mathbb{R}[x]$ have degree $d \ge 1$ and $d$ distinct real
roots $x_0 < x_1 < \dots < x_{d-1}$. Then $P'$ has $d - 1$ distinct simple real roots
$\xi_0 < \xi_1 < \dots < \xi_{d-2}$ strictly interlacing the roots of $P$, and these
account for all roots of $P'$. -/
theorem distinct_real_roots_interlace {P : Polynomial ℝ} (hd : 1 ≤ P.natDegree)
    {x : Fin P.natDegree → ℝ} (hx_mono : StrictMono x) (hx_roots : ∀ i, P.IsRoot (x i)) :
    ∃ ξ : Fin (P.natDegree - 1) → ℝ,
      StrictMono ξ ∧
      (∀ i : Fin (P.natDegree - 1),
        x ⟨i.val, by omega⟩ < ξ i ∧ ξ i < x ⟨i.val + 1, by omega⟩) ∧
      (∀ i : Fin (P.natDegree - 1), P.derivative.IsRoot (ξ i)) ∧
      P.derivative.roots.card = P.natDegree - 1 ∧
      (∀ i : Fin (P.natDegree - 1), P.derivative.rootMultiplicity (ξ i) = 1) := by
  have hP : P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at hd; omega
  have hno_extra : ∀ r : ℝ, P.IsRoot r → ∃ i : Fin P.natDegree, x i = r := by
    intro r hr
    by_contra hnot
    push Not at hnot
    let s : Finset ℝ := insert r (Finset.univ.image x)
    have hr_not_mem : r ∉ Finset.univ.image x := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact fun ⟨i, hi⟩ => hnot i hi
    have hcard_image : (Finset.univ.image x).card = P.natDegree := by
      rw [Finset.card_image_of_injective _ hx_mono.injective, Finset.card_fin]
    have hcard_s : s.card = P.natDegree + 1 := by
      rw [Finset.card_insert_of_notMem hr_not_mem, hcard_image]
    have hsub : s ⊆ P.roots.toFinset := by
      intro y hy
      rw [Multiset.mem_toFinset, mem_roots hP]
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact hr
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy'
        exact hx_roots i
    have hle : s.card ≤ P.natDegree := by
      calc s.card ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' P
    omega
  have hex_ξ : ∀ i : Fin (P.natDegree - 1),
      ∃ r ∈ Ioo (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩), P.derivative.IsRoot r := by
    intro i
    have hlt : x ⟨i.val, by omega⟩ < x ⟨i.val + 1, by omega⟩ :=
      hx_mono (by simp [Fin.lt_def])
    apply exists_root_derivative_between_consecutive_roots hlt
      (hx_roots ⟨i.val, by omega⟩) (hx_roots ⟨i.val + 1, by omega⟩)
    intro y hy hy0
    obtain ⟨j, hj⟩ := hno_extra y hy0
    rw [← hj] at hy
    have h1 : i.val < j.val := (hx_mono.lt_iff_lt.mp hy.1)
    have h2 : j.val < i.val + 1 := (hx_mono.lt_iff_lt.mp hy.2)
    omega
  choose ξ hξ_Ioo hξ_root using hex_ξ
  have hξ_interlace : ∀ i : Fin (P.natDegree - 1),
      x ⟨i.val, by omega⟩ < ξ i ∧ ξ i < x ⟨i.val + 1, by omega⟩ := fun i => hξ_Ioo i
  have hξ_mono : StrictMono ξ := by
    intro i j hij
    have h1 : ξ i < x ⟨i.val + 1, by omega⟩ := (hξ_interlace i).2
    have h2 : x ⟨i.val + 1, by omega⟩ ≤ x ⟨j.val, by omega⟩ := hx_mono.monotone (by
      change i.val + 1 ≤ j.val
      exact hij)
    have h3 : x ⟨j.val, by omega⟩ < ξ j := (hξ_interlace j).1
    linarith
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0
    have hdeg := natDegree_derivative P
    rw [h0, natDegree_zero] at hdeg
    by_cases hd1 : P.natDegree = 1
    · have : P.derivative = C (P.coeff 1) := by
        rw [eq_C_of_natDegree_eq_zero (show P.derivative.natDegree = 0 by rw [h0, natDegree_zero])]
        congr 1
        simp [coeff_derivative]
      have hc : P.coeff 1 ≠ 0 := by
        have hlc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP
        rwa [leadingCoeff, hd1] at hlc
      rw [this, C_eq_zero] at h0
      exact hc h0
    · omega
  have hcard_le : P.derivative.roots.card ≤ P.natDegree - 1 := by
    calc P.derivative.roots.card ≤ P.derivative.natDegree := card_roots' _
      _ ≤ P.natDegree - 1 := natDegree_derivative_le P
  have hsub : Finset.univ.image ξ ⊆ P.derivative.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots hP'_ne]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hξ_root i
  have hcard_img : (Finset.univ.image ξ).card = P.natDegree - 1 := by
    rw [Finset.card_image_of_injective _ hξ_mono.injective, Finset.card_fin]
  have hcard_eq : P.derivative.roots.card = P.natDegree - 1 := by
    have hge : P.natDegree - 1 ≤ P.derivative.roots.card := by
      calc P.natDegree - 1 = (Finset.univ.image ξ).card := hcard_img.symm
        _ ≤ P.derivative.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.derivative.roots.card := Multiset.toFinset_card_le _
    exact le_antisymm hcard_le hge
  have hsimple : ∀ i : Fin (P.natDegree - 1), P.derivative.rootMultiplicity (ξ i) = 1 := by
    intro i
    have hpos : 1 ≤ P.derivative.rootMultiplicity (ξ i) :=
      (rootMultiplicity_pos hP'_ne).mpr (hξ_root i)
    by_contra hne
    have hge2 : 2 ≤ P.derivative.rootMultiplicity (ξ i) := by omega
    have hsum_eq : ∑ y ∈ P.derivative.roots.toFinset, P.derivative.rootMultiplicity y =
        P.derivative.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq]
      congr 1
      ext y
      exact (count_roots P.derivative).symm
    have hsum_ge : P.natDegree ≤ ∑ y ∈ Finset.univ.image ξ, P.derivative.rootMultiplicity y := by
      have hmem : ξ i ∈ Finset.univ.image ξ := Finset.mem_image_of_mem ξ (Finset.mem_univ i)
      have hsplit := Finset.add_sum_erase (Finset.univ.image ξ)
        (fun y => P.derivative.rootMultiplicity y) hmem
      have hrest : P.natDegree - 2 ≤ ∑ y ∈ (Finset.univ.image ξ).erase (ξ i),
          P.derivative.rootMultiplicity y := by
        calc P.natDegree - 2 = ((Finset.univ.image ξ).erase (ξ i)).card := by
              rw [Finset.card_erase_of_mem hmem, hcard_img]; omega
          _ = ∑ _y ∈ (Finset.univ.image ξ).erase (ξ i), 1 := by simp
          _ ≤ ∑ y ∈ (Finset.univ.image ξ).erase (ξ i), P.derivative.rootMultiplicity y := by
              apply Finset.sum_le_sum
              intro y hy
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hy)
              exact (rootMultiplicity_pos hP'_ne).mpr (hξ_root j)
      omega
    have hsum_le : ∑ y ∈ Finset.univ.image ξ, P.derivative.rootMultiplicity y ≤
        ∑ y ∈ P.derivative.roots.toFinset, P.derivative.rootMultiplicity y :=
      Finset.sum_le_sum_of_subset hsub
    omega
  exact ⟨ξ, hξ_mono, hξ_interlace, hξ_root, hcard_eq, hsimple⟩

/-! ## Zone 6: Non-Vacuity Witness -/

/-- Concrete witness: `P(x) = x(x - 1)(x - 2)` has 3 distinct real roots `0 < 1 < 2`,
so `distinct_real_roots_interlace` yields 2 interlacing simple real roots of `P'`. -/
example : ∃ (P : Polynomial ℝ) (x : Fin 3 → ℝ),
    P.natDegree = 3 ∧ StrictMono x ∧ (∀ i, P.IsRoot (x i)) := by
  refine ⟨X * (X - C 1) * (X - C 2), ![0, 1, 2], ?_, ?_, ?_⟩
  · compute_degree!
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · intro i
    fin_cases i <;> simp [IsRoot]

/-! ## Zone 7: Sensitivity Counterexample -/

/-- Sensitivity counterexample: Dropping the consecutive-root hypothesis invalidates
Proposition 1. For `P(x) = x(x - 1)(x - 2)`, `P(0) = P(2) = 0`, yet `P'(x) = 3x^2 - 6x + 2`
has two (even!) real roots in `(0, 2)`, both simple. -/
theorem sensitivity_nonconsecutive_even_roots :
    let P : Polynomial ℝ := X * (X - C 1) * (X - C 2)
    P.IsRoot 0 ∧ P.IsRoot 2 ∧
    ¬ Odd ((P.derivative.roots.filter (fun ξ => (0 : ℝ) < ξ ∧ ξ < 2)).card) := by
  intro P
  refine ⟨by simp [P, IsRoot], by simp [P, IsRoot], ?_⟩
  have hP' : P.derivative = C 3 * X ^ 2 - C 6 * X + C 2 := by
    dsimp [P]
    simp [derivative_mul, derivative_sub, derivative_X, derivative_C]
    simp only [map_ofNat]
    ring
  have hQa : 0 < P.derivative.eval (1 / 4 : ℝ) := by rw [hP']; norm_num
  have hQb : 0 < P.derivative.eval (7 / 4 : ℝ) := by rw [hP']; norm_num
  have hno_left : ∀ ξ, P.derivative.IsRoot ξ → 0 < ξ → ξ ≤ 1 / 4 → False := by
    intro ξ hr _ hle
    have hval : 3 * ξ ^ 2 - 6 * ξ + 2 = 0 := by
      have := IsRoot.eq_zero hr
      rw [hP'] at this
      simpa using this
    nlinarith
  have hno_right : ∀ ξ, P.derivative.IsRoot ξ → 7 / 4 ≤ ξ → ξ < 2 → False := by
    intro ξ hr hge _
    have hval : 3 * ξ ^ 2 - 6 * ξ + 2 = 0 := by
      have := IsRoot.eq_zero hr
      rw [hP'] at this
      simpa using this
    nlinarith
  have hP'_ne : P.derivative ≠ 0 := by
    intro h0; rw [h0, eval_zero] at hQa; exact lt_irrefl 0 hQa
  have hfilt : P.derivative.roots.filter (fun ξ => (0 : ℝ) < ξ ∧ ξ < 2) =
      P.derivative.roots.filter (fun ξ => (1 / 4 : ℝ) < ξ ∧ ξ < 7 / 4) := by
    apply Multiset.filter_congr
    intro ξ hξ
    have hr := (mem_roots hP'_ne).mp hξ
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨lt_of_not_ge (fun hle => hno_left ξ hr h1 hle),
             lt_of_not_ge (fun hge => hno_right ξ hr hge h2)⟩
    · intro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  rw [hfilt, ← eval_mul_neg_iff_odd_card_roots_Ioo (by norm_num) hQa.ne' hQb.ne']
  linarith [mul_pos hQa hQb]

end QuantBible.RealAnalysis1.Module5.Chapter3.PolynomialRootInterlacing
