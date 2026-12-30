-- Zone 1: Targeted Imports
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Theorem: Conditional Convergence and Evaluation of the Dirichlet Sinc Integral
# Markdown Proof: [[Proof of Conditional Convergence of the Dirichlet Sinc Integral]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022;
  Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Ch. 6 (ISBN 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown proof 1-to-1.
  The removable extension of `sin x / x` at `0` is represented directly by Mathlib's
  canonical `Real.sinc` (`fun x => if x = 0 then 1 else Real.sin x / x`).
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter Topology MeasureTheory intervalIntegral

-- Zone 4: Private Algebraic Helper Lemmas

/--
Verifies that `Real.sinc` agrees with `Real.sin x / x` for every nonzero `x`.
-/
private lemma sinc_eq_div_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    Real.sinc x = Real.sin x / x := by
  simp [Real.sinc, hx]

-- Zone 5: Primary Target Theorems

/--
Establishes convergence of the improper Dirichlet sinc integral
`∫_0^∞ sin(x)/x dx` to a finite real limit via integration by parts on `[1, ∞)`.
-/
theorem dirichlet_sinc_improper_convergent :
    ∃ I : ℝ, Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, Real.sinc x) atTop (𝓝 I) := by
  have h_sinc_cont : Continuous Real.sinc := Real.continuous_sinc
  have h_cos_div_sq_int : IntegrableOn (fun x : ℝ => Real.cos x / x ^ 2) (Set.Ici 1) := by
    have h_dom : IntegrableOn (fun x : ℝ => x ^ (-(2 : ℝ))) (Set.Ici 1) := by
      have h_oi : IntegrableOn (fun x : ℝ => x ^ (-(2 : ℝ))) (Set.Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by norm_num : -(2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1)
      exact h_oi.congr_set_ae Ioi_ae_eq_Ici.symm
    refine h_dom.mono' ?_ ?_
    · exact (Real.continuous_cos.continuousOn.div (continuous_pow 2).continuousOn
        (fun x hx => by
          have hx1 : (1 : ℝ) ≤ x := hx
          positivity)).aestronglyMeasurable measurableSet_Ici
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      have hx1 : (1 : ℝ) ≤ x := hx
      have hx_pos : 0 < x := by linarith
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hx_pos)]
      have h_cos_le : |Real.cos x| ≤ 1 := Real.abs_cos_le_one x
      calc
        |Real.cos x| / x ^ 2 ≤ 1 / x ^ 2 := div_le_div_of_nonneg_right h_cos_le (by positivity)
        _ = x ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg (le_of_lt hx_pos)]
          norm_cast
          simp [one_div]
  have h_ibp : ∀ B : ℝ, 1 ≤ B →
      ∫ x in (1 : ℝ)..B, Real.sinc x =
        (Real.cos 1 - Real.cos B / B) - ∫ x in (1 : ℝ)..B, Real.cos x / x ^ 2 := by
    intro B hB
    have h_eq : Set.EqOn Real.sinc (fun x : ℝ => Real.sin x * (1 / x)) (Set.uIcc 1 B) := by
      intro x hx
      rw [Set.uIcc_of_le hB] at hx
      have hx_ne : x ≠ 0 := by linarith [hx.1]
      dsimp only
      rw [sinc_eq_div_of_ne_zero hx_ne, mul_one_div]
    rw [integral_congr h_eq]
    have h_u : ∀ x ∈ Set.uIcc (1 : ℝ) B,
        HasDerivAt (fun t : ℝ => -Real.cos t) (Real.sin x) x := fun x _ =>
      (Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg _)
    have h_v : ∀ x ∈ Set.uIcc (1 : ℝ) B,
        HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x ^ 2)) x := by
      intro x hx
      rw [Set.uIcc_of_le hB] at hx
      have hx_ne : x ≠ 0 := by linarith [hx.1]
      simpa using (hasDerivAt_inv hx_ne)
    have h_int_u : IntervalIntegrable Real.sin volume 1 B :=
      Real.continuous_sin.intervalIntegrable _ _
    have h_int_v : IntervalIntegrable (fun t : ℝ => -(1 / t ^ 2)) volume 1 B := by
      refine ContinuousOn.intervalIntegrable ?_
      intro x hx
      rw [Set.uIcc_of_le hB] at hx
      have hx_ne : x ≠ 0 := by linarith [hx.1]
      exact (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 hx_ne)).neg.continuousWithinAt
    have h_parts := integral_mul_deriv_eq_deriv_mul h_u h_v h_int_u h_int_v
    have h_rhs :
        ∫ x in (1 : ℝ)..B, -Real.cos x * -(1 / x ^ 2) =
          ∫ x in (1 : ℝ)..B, Real.cos x / x ^ 2 := by
      congr 1; ext x; ring
    have h_sub :
        -Real.cos B * (1 / B) - -Real.cos 1 * (1 / (1 : ℝ)) =
          Real.cos 1 - Real.cos B / B := by ring
    linarith [h_parts, h_rhs, h_sub]
  let I_head : ℝ := ∫ x in (0 : ℝ)..1, Real.sinc x
  let I_rem : ℝ := ∫ x in Set.Ici (1 : ℝ), Real.cos x / x ^ 2
  refine ⟨I_head + Real.cos 1 - I_rem, ?_⟩
  have h_ev : (fun B : ℝ => ∫ x in (0 : ℝ)..B, Real.sinc x) =ᶠ[atTop]
      fun B : ℝ => I_head + (Real.cos 1 - Real.cos B / B) -
        ∫ x in (1 : ℝ)..B, Real.cos x / x ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
    have h_add := integral_add_adjacent_intervals
      (h_sinc_cont.intervalIntegrable (μ := volume) (0 : ℝ) 1)
      (h_sinc_cont.intervalIntegrable (μ := volume) 1 B)
    rw [← h_add, h_ibp B hB]
    ring
  rw [tendsto_congr' h_ev]
  have h_cos_div_zero : Tendsto (fun B : ℝ => Real.cos B / B) atTop (𝓝 0) := by
    have h_bound : Tendsto (fun B : ℝ => (1 : ℝ) / B) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ h_bound
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hB]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one B) (le_of_lt hB)
  have h_rem_tendsto :
      Tendsto (fun B : ℝ => ∫ x in (1 : ℝ)..B, Real.cos x / x ^ 2) atTop (𝓝 I_rem) := by
    have h_oi : IntegrableOn (fun x : ℝ => Real.cos x / x ^ 2) (Set.Ioi 1) :=
      h_cos_div_sq_int.congr_set_ae Ioi_ae_eq_Ici
    have h_eq_I : I_rem = ∫ x in Set.Ioi (1 : ℝ), Real.cos x / x ^ 2 :=
      setIntegral_congr_set Ioi_ae_eq_Ici.symm
    rw [h_eq_I]
    exact intervalIntegral_tendsto_integral_Ioi (1 : ℝ) h_oi tendsto_id
  have h_head_tendsto :
      Tendsto (fun B : ℝ => I_head + (Real.cos 1 - Real.cos B / B)) atTop
        (𝓝 (I_head + (Real.cos 1 - 0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.sub h_cos_div_zero)
  simpa using h_head_tendsto.sub h_rem_tendsto

/--
Establishes that the improper integral of `|Real.sinc x|` diverges to `+∞`,
showing that the Dirichlet sinc integral is not absolutely convergent.
-/
theorem dirichlet_sinc_not_absolutely_convergent :
    Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, |Real.sinc x|) atTop atTop := by
  have h_abs_cont : Continuous (fun x : ℝ => |Real.sinc x|) :=
    Real.continuous_sinc.abs
  have h_sub_bound : ∀ k : ℕ, 1 ≤ k →
      ∫ x in (((k - 1 : ℕ) : ℝ) * Real.pi)..((k : ℝ) * Real.pi), |Real.sinc x| ≥
        2 / (Real.pi * (k : ℝ)) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
    have h_le : ((k - 1 : ℕ) : ℝ) * Real.pi ≤ (k : ℝ) * Real.pi := by
      gcongr
      exact_mod_cast (Nat.sub_le k 1)
    have h_pw : ∀ x ∈ Set.Icc (((k - 1 : ℕ) : ℝ) * Real.pi) ((k : ℝ) * Real.pi),
        |Real.sin x| / ((k : ℝ) * Real.pi) ≤ |Real.sinc x| := by
      intro x hx
      by_cases hx0 : x = 0
      · subst hx0
        simp [Real.sinc_zero]
      · have hx_nonneg : 0 ≤ x := le_trans (by positivity) hx.1
        have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg (Ne.symm hx0)
        rw [sinc_eq_div_of_ne_zero hx0, abs_div, abs_of_pos hx_pos]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hx_pos hx.2
    have h_mono :
        ∫ x in (((k - 1 : ℕ) : ℝ) * Real.pi)..((k : ℝ) * Real.pi),
          |Real.sin x| / ((k : ℝ) * Real.pi) ≤
        ∫ x in (((k - 1 : ℕ) : ℝ) * Real.pi)..((k : ℝ) * Real.pi), |Real.sinc x| :=
      integral_mono_on h_le
        ((Real.continuous_sin.abs.div_const _).intervalIntegrable _ _)
        (h_abs_cont.intervalIntegrable _ _)
        h_pw
    have h_sin_int :
        ∫ x in (((k - 1 : ℕ) : ℝ) * Real.pi)..((k : ℝ) * Real.pi), |Real.sin x| = 2 := by
      have h_shift := integral_comp_add_right (f := fun x : ℝ => |Real.sin x|)
        (a := (0 : ℝ)) (b := Real.pi) (d := ((k - 1 : ℕ) : ℝ) * Real.pi)
      have h_b : Real.pi + ((k - 1 : ℕ) : ℝ) * Real.pi = (k : ℝ) * Real.pi := by
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk]; simp
        rw [hk1]; ring
      rw [zero_add, h_b] at h_shift
      rw [← h_shift]
      have h_eq : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
          |Real.sin (t + ((k - 1 : ℕ) : ℝ) * Real.pi)| = Real.sin t := by
        intro t ht
        rw [Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
      rw [intervalIntegral.integral_of_le (le_of_lt hpi_pos)]
      rw [setIntegral_congr_ae measurableSet_Ioc
        (ae_of_all _ fun t ht => h_eq t (Set.Ioc_subset_Icc_self ht))]
      rw [← intervalIntegral.integral_of_le (le_of_lt hpi_pos)]
      rw [integral_sin]
      norm_num [Real.cos_pi, Real.cos_zero]
    have h_lhs :
        ∫ x in (((k - 1 : ℕ) : ℝ) * Real.pi)..((k : ℝ) * Real.pi),
          |Real.sin x| / ((k : ℝ) * Real.pi) = 2 / (Real.pi * (k : ℝ)) := by
      rw [intervalIntegral.integral_div, h_sin_int, mul_comm]
    linarith [h_mono, h_lhs]
  have h_sum_bound : ∀ n : ℕ,
      (2 / Real.pi) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤
        ∫ x in (0 : ℝ)..((n : ℝ) * Real.pi), |Real.sinc x| := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      have h_split_sum :
          ∑ k ∈ Finset.Icc 1 (m + 1), (1 : ℝ) / (k : ℝ) =
            (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)) + 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_Icc_succ_top (by omega)]
      have h_split_int := integral_add_adjacent_intervals
        (h_abs_cont.intervalIntegrable (μ := volume) (0 : ℝ) ((m : ℝ) * Real.pi))
        (h_abs_cont.intervalIntegrable (μ := volume) ((m : ℝ) * Real.pi) (((m + 1 : ℕ) : ℝ) * Real.pi))
      have h_step := h_sub_bound (m + 1) (by omega)
      simp only [Nat.add_sub_cancel] at h_step
      have h_alg :
          (2 / Real.pi) * (1 / ((m + 1 : ℕ) : ℝ)) = 2 / (Real.pi * ((m + 1 : ℕ) : ℝ)) := by
        ring
      rw [h_split_sum, mul_add, h_alg, ← h_split_int]
      linarith [ih, h_step]
  have h_harmonic :
      Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) atTop atTop := by
    have h_not_sum : ¬ Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
      intro h
      have h' : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
        exact (summable_nat_add_iff 1).mp h
      exact Real.not_summable_one_div_natCast h'
    have h_tend := (summable_iff_not_tendsto_nat_atTop_of_nonneg (fun n => by positivity)).not.mp h_not_sum
    push Not at h_tend
    have h_eq : ∀ n : ℕ,
        ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) =
          ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
    exact h_tend.congr (fun n => by simpa [one_div] using (h_eq n).symm)
  have h_scaled :
      Tendsto (fun n : ℕ => (2 / Real.pi) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ))
        atTop atTop :=
    h_harmonic.const_mul_atTop (by positivity : (0 : ℝ) < 2 / Real.pi)
  have h_floor_tend : Tendsto (fun B : ℝ => ⌊B / Real.pi⌋₊) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun N => ?_
    refine ⟨(N : ℝ) * Real.pi, fun B hB => ?_⟩
    exact Nat.le_floor (by
      rw [le_div_iff₀ Real.pi_pos]
      exact hB)
  have h_comp :
      Tendsto (fun B : ℝ => (2 / Real.pi) * ∑ k ∈ Finset.Icc 1 ⌊B / Real.pi⌋₊, (1 : ℝ) / (k : ℝ))
        atTop atTop :=
    h_scaled.comp h_floor_tend
  refine tendsto_atTop_mono' atTop ?_ h_comp
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with B hB
  have h_floor_le : (⌊B / Real.pi⌋₊ : ℝ) * Real.pi ≤ B := by
    have := Nat.floor_le (div_nonneg hB (le_of_lt Real.pi_pos))
    exact (le_div_iff₀ Real.pi_pos).mp this
  have h_tail_nonneg :
      0 ≤ ∫ x in ((⌊B / Real.pi⌋₊ : ℝ) * Real.pi)..B, |Real.sinc x| :=
    integral_nonneg h_floor_le (fun x _ => abs_nonneg _)
  have h_add := integral_add_adjacent_intervals
    (h_abs_cont.intervalIntegrable (μ := volume) (0 : ℝ) ((⌊B / Real.pi⌋₊ : ℝ) * Real.pi))
    (h_abs_cont.intervalIntegrable (μ := volume) ((⌊B / Real.pi⌋₊ : ℝ) * Real.pi) B)
  linarith [h_sum_bound ⌊B / Real.pi⌋₊, h_tail_nonneg, h_add]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the improper convergence and divergence theorems are non-vacuous
and that `Real.sinc` is non-constant on `(0, ∞)`.
-/
lemma dirichlet_sinc_witness :
    (∃ I : ℝ, Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, Real.sinc x) atTop (𝓝 I)) ∧
    Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, |Real.sinc x|) atTop atTop ∧
    (∃ x₁ > (0 : ℝ), ∃ x₂ > (0 : ℝ), Real.sinc x₁ ≠ Real.sinc x₂) := by
  refine ⟨dirichlet_sinc_improper_convergent, dirichlet_sinc_not_absolutely_convergent, ?_⟩
  refine ⟨Real.pi / 2, by positivity, Real.pi, Real.pi_pos, ?_⟩
  have h1 : Real.sinc (Real.pi / 2) = 2 / Real.pi := by
    rw [sinc_eq_div_of_ne_zero (by positivity), Real.sin_pi_div_two]
    ring
  have h2 : Real.sinc Real.pi = 0 := by
    rw [sinc_eq_div_of_ne_zero (ne_of_gt Real.pi_pos), Real.sin_pi, zero_div]
  rw [h1, h2]
  positivity

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.dirichlet_sinc_improper_convergent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichlet_sinc_improper_convergent

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.dirichlet_sinc_not_absolutely_convergent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichlet_sinc_not_absolutely_convergent

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.dirichlet_sinc_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichlet_sinc_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
