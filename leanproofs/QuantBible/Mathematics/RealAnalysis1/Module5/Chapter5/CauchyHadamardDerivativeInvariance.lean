import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Cauchy-Hadamard Derivative Invariance

Backlink: [[Proof of Cauchy-Hadamard Derivative Invariance]]

## Structure (7 zones)
1. Imports & docstring
2. Root factor limit: `lim_{n → ∞} n^{1/n} = 1`
3. Product rule for `Filter.limsup` in `ENNReal` when `b n → B ∈ (0, ∞)`
4. Cauchy-Hadamard reciprocal radius & derivative invariance (`m = 1`)
5. Higher-order derivative invariance by induction on `m : ℕ`
6. Non-vacuity witness (geometric series `c n = 1`, radius `1`)
7. Sensitivity counterexample (multiplier `b n = 2` breaks invariance)
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance

open Filter Topology

/-! ## Zone 2: Evaluation of the root factor limit -/

/-- **Root factor limit:** `lim_{n → ∞} n^{1/n} = 1`. -/
theorem tendsto_nat_rpow_inv :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (r := (1 : ℝ)) zero_lt_one
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
      simpa [Real.rpow_one] using h1.tendsto_div_nhds_zero
    exact h2.comp tendsto_natCast_atTop_atTop
  have hexp :
      Tendsto (fun n : ℕ => Real.exp (Real.log (n : ℝ) / (n : ℝ))) atTop (nhds (Real.exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog
  rw [Real.exp_zero] at hexp
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rw [Real.rpow_def_of_pos hn_pos, one_div, div_eq_mul_inv]

/-! ## Zone 3: Product rule for `Filter.limsup` in `ENNReal` -/

/-- Scaling a `limsup` in `ENNReal` by a finite positive constant. -/
lemma limsup_const_mul_ennreal {a : ℕ → ENNReal} {c : ENNReal}
    (hc0 : c ≠ 0) (hc_top : c ≠ ⊤) :
    limsup (fun n => c * a n) atTop = c * limsup a atTop := by
  have hle : ∀ (d : ENNReal) (f : ℕ → ENNReal),
      d ≠ 0 → d ≠ ⊤ → limsup (fun n => d * f n) atTop ≤ d * limsup f atTop := by
    intro d f hd0 hd_top
    have hdiv : limsup (fun n => d * f n) atTop / d ≤ limsup f atTop := by
      rw [limsup_eq]
      refine le_sInf fun y hy => ?_
      rw [ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl hd_top), mul_comm]
      exact sInf_le (hy.mono fun n hn => mul_le_mul_right hn d)
    exact (ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl hd_top)).mp hdiv |>.trans_eq (mul_comm _ _)
  apply le_antisymm (hle c a hc0 hc_top)
  have h := hle c⁻¹ (fun n => c * a n) (ENNReal.inv_ne_zero.mpr hc_top) (ENNReal.inv_ne_top.mpr hc0)
  have hcancel : (fun n => c⁻¹ * (c * a n)) = a := by
    ext n; rw [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul]
  rw [hcancel] at h
  calc c * limsup a atTop
      ≤ c * (c⁻¹ * limsup (fun n => c * a n) atTop) := mul_le_mul_right h c
    _ = limsup (fun n => c * a n) atTop := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul]

/-- **Product rule for `limsup` in `ENNReal`:**
If `b n → B` with `0 < B < ⊤`, then `limsup (a n * b n) = B * limsup a n`. -/
theorem limsup_mul_of_tendsto_ennreal {a b : ℕ → ENNReal} {B : ENNReal}
    (hB0 : B ≠ 0) (hB_top : B ≠ ⊤)
    (hb : Tendsto b atTop (nhds B)) :
    limsup (fun n => a n * b n) atTop = B * limsup a atTop := by
  set L : ENNReal := limsup (fun n => a n * b n) atTop
  set S : ENNReal := limsup a atTop
  apply le_antisymm
  · -- Upper bound: L ≤ B * S
    have hle_mul : ∀ r : ENNReal, 1 < r → r ≠ ⊤ → L ≤ (r * B) * S := by
      intro r hr hr_top
      have hlt : B < r * B := by
        simpa [mul_one, mul_comm] using ENNReal.mul_lt_mul_right hB0 hB_top hr
      have hev : ∀ᶠ n in atTop, a n * b n ≤ (r * B) * a n := by
        filter_upwards [hb.eventually (ge_mem_nhds hlt)] with n hn
        calc a n * b n = b n * a n := mul_comm _ _
          _ ≤ (r * B) * a n := mul_le_mul_left hn (a n)
      calc L = limsup (fun n => a n * b n) atTop := rfl
        _ ≤ limsup (fun n => (r * B) * a n) atTop := limsup_le_limsup hev
        _ = (r * B) * S :=
            limsup_const_mul_ennreal (mul_ne_zero (lt_trans zero_lt_one hr).ne' hB0)
              (ENNReal.mul_ne_top hr_top hB_top)
    by_cases hS_top : S = ⊤
    · rw [hS_top, ENNReal.mul_top hB0]; exact le_top
    · by_cases hS0 : S = 0
      · have h := hle_mul 2 (by norm_num) (by norm_num)
        rw [hS0, mul_zero] at h ⊢; exact h
      · have h_tend :
            Tendsto (fun k : ℕ => ((1 : ENNReal) + (1 : ENNReal) / (k + 1 : ℕ)) * (B * S))
              atTop (nhds (1 * (B * S))) := by
          refine ENNReal.Tendsto.mul_const ?_ (Or.inr (ENNReal.mul_ne_top hB_top hS_top))
          have h0 : Tendsto (fun k : ℕ => (1 : ENNReal) / (k + 1 : ℕ)) atTop (nhds 0) := by
            have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
            simpa [one_div, Function.comp_def, Nat.cast_add, Nat.cast_one] using this
          simpa using tendsto_const_nhds.add h0
        rw [one_mul] at h_tend
        refine ge_of_tendsto h_tend (Eventually.of_forall fun k => ?_)
        have hk_gt : (1 : ENNReal) < 1 + 1 / (k + 1 : ℕ) := by
          have hpos : (0 : ENNReal) < 1 / (k + 1 : ℕ) := by simp
          simpa using ENNReal.add_lt_add_left (ENNReal.one_ne_top) hpos
        have hk_top : (1 : ENNReal) + 1 / (k + 1 : ℕ) ≠ ⊤ := by
          refine ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ?_⟩
          exact ENNReal.div_ne_top ENNReal.one_ne_top (by simp)
        simpa [mul_assoc] using hle_mul (1 + 1 / (k + 1 : ℕ)) hk_gt hk_top
  · -- Lower bound: B * S ≤ L
    have hge_mul : ∀ r : ENNReal, r < 1 → r ≠ 0 → (r * B) * S ≤ L := by
      intro r hr hr0
      have hlt : r * B < B := by
        simpa [mul_one, mul_comm] using ENNReal.mul_lt_mul_right hB0 hB_top hr
      have hr_top : r ≠ ⊤ := (lt_of_lt_of_le hr le_top).ne
      have hev : ∀ᶠ n in atTop, (r * B) * a n ≤ a n * b n := by
        filter_upwards [hb.eventually (le_mem_nhds hlt)] with n hn
        calc (r * B) * a n ≤ b n * a n := mul_le_mul_left hn (a n)
          _ = a n * b n := mul_comm _ _
      calc (r * B) * S = limsup (fun n => (r * B) * a n) atTop :=
            (limsup_const_mul_ennreal (mul_ne_zero hr0 hB0)
              (ENNReal.mul_ne_top hr_top hB_top)).symm
        _ ≤ limsup (fun n => a n * b n) atTop := limsup_le_limsup hev
    by_cases hS_top : S = ⊤
    · rw [hS_top, ENNReal.mul_top hB0]
      have h := hge_mul (1 / 2) (by norm_num) (by norm_num)
      rw [hS_top, ENNReal.mul_top (mul_ne_zero (by norm_num) hB0)] at h
      exact h
    · by_cases hS0 : S = 0
      · rw [hS0, mul_zero]; exact zero_le
      · have h_tend :
            Tendsto (fun k : ℕ => ((1 : ENNReal) - 1 / (k + 2 : ℕ)) * (B * S))
              atTop (nhds (1 * (B * S))) := by
          refine ENNReal.Tendsto.mul_const ?_ (Or.inr (ENNReal.mul_ne_top hB_top hS_top))
          have h0 : Tendsto (fun k : ℕ => (1 : ENNReal) / (k + 2 : ℕ)) atTop (nhds 0) := by
            have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 2)
            simpa [one_div, Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using this
          simpa using ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
        rw [one_mul] at h_tend
        refine le_of_tendsto h_tend (Eventually.of_forall fun k => ?_)
        have hk_lt : (1 : ENNReal) - 1 / (k + 2 : ℕ) < 1 := by
          have hpos : (0 : ENNReal) < 1 / (k + 2 : ℕ) := by simp
          exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
        have hk_ne0 : (1 : ENNReal) - 1 / (k + 2 : ℕ) ≠ 0 := by
          have hlt1 : (1 : ENNReal) / (k + 2 : ℕ) < 1 := by
            rw [ENNReal.div_lt_iff (Or.inl (by simp)) (Or.inl (by simp)), one_mul]
            exact_mod_cast (by omega : 1 < k + 2)
          exact (tsub_pos_of_lt hlt1).ne'
        simpa [mul_assoc] using hge_mul (1 - 1 / (k + 2 : ℕ)) hk_lt hk_ne0

/-! ## Zone 4: Application to Cauchy-Hadamard reciprocal radius -/

/-- The Cauchy-Hadamard radius of convergence of a formal power series `∑ c n (z - z₀)^n`,
defined in `ENNReal = [0, ∞]` as `(limsup_{n → ∞} |c n|^{1/n})⁻¹`. -/
noncomputable def radiusOfConvergence (c : ℕ → ℂ) : ENNReal :=
  (limsup (fun n : ℕ => ENNReal.ofReal (‖c n‖ ^ (1 / (n : ℝ)))) atTop)⁻¹

/-- **Cauchy-Hadamard limsup invariance:**
Multiplying coefficients by `n` leaves `limsup_{n → ∞} |c n|^{1/n}` unchanged. -/
theorem cauchy_hadamard_limsup_invariance (c : ℕ → ℂ) :
    limsup (fun n : ℕ => ENNReal.ofReal (‖(n : ℂ) * c n‖ ^ (1 / (n : ℝ)))) atTop =
    limsup (fun n : ℕ => ENNReal.ofReal (‖c n‖ ^ (1 / (n : ℝ)))) atTop := by
  have heq : (fun n : ℕ => ENNReal.ofReal (‖(n : ℂ) * c n‖ ^ (1 / (n : ℝ)))) =
      (fun n : ℕ => ENNReal.ofReal (‖c n‖ ^ (1 / (n : ℝ))) *
        ENNReal.ofReal ((n : ℝ) ^ (1 / (n : ℝ)))) := by
    ext n
    rw [norm_mul, Complex.norm_natCast, Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg (c n)),
      ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg n) _), mul_comm]
  rw [heq]
  have hb : Tendsto (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ (1 / (n : ℝ)))) atTop (nhds 1) := by
    simpa [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal tendsto_nat_rpow_inv
  simpa [one_mul] using limsup_mul_of_tendsto_ennreal (B := 1) one_ne_zero ENNReal.one_ne_top hb

/-- **Cauchy-Hadamard Derivative Invariance (`m = 1`):**
The formal derivative series `∑ n c n (z - z₀)^n` has the same radius of convergence
as the original series `∑ c n (z - z₀)^n`. -/
theorem cauchy_hadamard_deriv_invariance (c : ℕ → ℂ) :
    radiusOfConvergence (fun n => (n : ℂ) * c n) = radiusOfConvergence c := by
  simp only [radiusOfConvergence, cauchy_hadamard_limsup_invariance]

/-! ## Zone 5: Higher-order derivative invariance -/

/-- For any fixed `m : ℕ`, `lim_{n → ∞} (n - m)^{1/n} = 1`. -/
lemma tendsto_nat_sub_rpow_inv (m : ℕ) :
    Tendsto (fun n : ℕ => ((n - m : ℕ) : ℝ) ^ (1 / (n : ℝ))) atTop (nhds 1) := by
  have hlower : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ (1 / (n : ℝ))) * ((n : ℝ) ^ (1 / (n : ℝ))))
      atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hhalf :
      Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (1 / (n : ℝ))) atTop (nhds ((1 / 2 : ℝ) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)).tendsto.comp hinv
    rw [Real.rpow_zero] at hhalf
    simpa using hhalf.mul tendsto_nat_rpow_inv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower tendsto_nat_rpow_inv ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 * m)] with n hn
    have hle : (1 / 2 : ℝ) * (n : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - m) := by omega
      have hcast : (n : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg n)]
    exact Real.rpow_le_rpow (by positivity) hle (by positivity)
  · filter_upwards with n
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n m) (by positivity)

/-- **Higher-Order Cauchy-Hadamard Derivative Invariance:**
For every `m : ℕ`, the `m`-th formal derivative factor `n(n-1)⋯(n-m+1) = n.descFactorial m`
preserves the Cauchy-Hadamard radius of convergence. -/
theorem cauchy_hadamard_iter_deriv_invariance (c : ℕ → ℂ) (m : ℕ) :
    radiusOfConvergence (fun n => (Nat.descFactorial n m : ℂ) * c n) = radiusOfConvergence c := by
  induction m with
  | zero =>
    simp [Nat.descFactorial_zero]
  | succ m ih =>
    have heq : (fun n : ℕ =>
          ENNReal.ofReal (‖(Nat.descFactorial n (m + 1) : ℂ) * c n‖ ^ (1 / (n : ℝ)))) =
        (fun n : ℕ => ENNReal.ofReal (‖(Nat.descFactorial n m : ℂ) * c n‖ ^ (1 / (n : ℝ))) *
          ENNReal.ofReal (((n - m : ℕ) : ℝ) ^ (1 / (n : ℝ)))) := by
      ext n
      have hfac : (Nat.descFactorial n (m + 1) : ℂ) * c n =
          ((n - m : ℕ) : ℂ) * ((Nat.descFactorial n m : ℂ) * c n) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, mul_assoc]
      rw [hfac, norm_mul, Complex.norm_natCast,
        Real.mul_rpow (Nat.cast_nonneg _) (norm_nonneg _),
        ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _), mul_comm]
    have hb :
        Tendsto (fun n : ℕ => ENNReal.ofReal (((n - m : ℕ) : ℝ) ^ (1 / (n : ℝ))))
          atTop (nhds 1) := by
      simpa [ENNReal.ofReal_one] using ENNReal.tendsto_ofReal (tendsto_nat_sub_rpow_inv m)
    have hstep : radiusOfConvergence (fun n => (Nat.descFactorial n (m + 1) : ℂ) * c n) =
        radiusOfConvergence (fun n => (Nat.descFactorial n m : ℂ) * c n) := by
      simp only [radiusOfConvergence, heq]
      congr 1
      simpa [one_mul] using limsup_mul_of_tendsto_ennreal (B := 1) one_ne_zero ENNReal.one_ne_top hb
    exact hstep.trans ih

/-! ## Zone 6: Non-vacuity witness -/

/-- Concrete witness: the geometric series `c n = 1` has `radiusOfConvergence = 1`,
and its derivative coefficient sequence `n · 1` also has `radiusOfConvergence = 1`. -/
example :
    radiusOfConvergence (fun _ : ℕ => (1 : ℂ)) = 1 ∧
    radiusOfConvergence (fun n : ℕ => (n : ℂ) * (1 : ℂ)) = 1 := by
  have h1 : radiusOfConvergence (fun _ : ℕ => (1 : ℂ)) = 1 := by
    simp [radiusOfConvergence]
  exact ⟨h1, by rw [cauchy_hadamard_deriv_invariance, h1]⟩

/-! ## Zone 7: Sensitivity counterexample -/

/-- Sensitivity counterexample: dropping `lim_{n → ∞} b n = 1` in the `limsup` product rule
breaks invariance. With `a n = 1` and constant multiplier `b n = 2`,
`limsup (a n * b n) = 2 ≠ 1 = limsup a n`. -/
theorem const_two_breaks_invariance :
    limsup (fun _ : ℕ => (1 : ENNReal) * 2) atTop ≠ limsup (fun _ : ℕ => (1 : ENNReal)) atTop := by
  simp [limsup_const]

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter5.CauchyHadamardDerivativeInvariance
