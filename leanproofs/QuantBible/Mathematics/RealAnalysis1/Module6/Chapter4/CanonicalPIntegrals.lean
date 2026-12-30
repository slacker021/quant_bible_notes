import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Convergence Criteria for Canonical p-Integrals
# Markdown Proof: [[Proof of the Convergence Criteria for Canonical p-Integrals]]
# Primary Source: Standard Real Analysis (Improper Riemann Integrals and p-Integral Criteria)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter Topology intervalIntegral

-- Zone 4: Private Algebraic Helper Lemmas

/--
Evaluates the proper integral of `x ^ (-p)` on `[a, B]` for `0 < a`, `a ≤ B`, and `p ≠ 1`.
-/
private lemma integral_rpow_neg_ne_one
    (p a B : ℝ)
    (hp : p ≠ 1)
    (ha : 0 < a)
    (hB : a ≤ B) :
    ∫ x in a..B, x ^ (-p) = (B ^ (1 - p) - a ^ (1 - p)) / (1 - p) := by
  have h_zero_not_mem : (0 : ℝ) ∉ Set.uIcc a B := by
    rw [Set.uIcc_of_le hB]
    intro h0
    linarith [h0.1]
  have h_ne : (-p) ≠ -1 := by intro h; apply hp; linarith
  have h_int : ∫ x in a..B, x ^ (-p) = (B ^ (-p + 1) - a ^ (-p + 1)) / (-p + 1) :=
    integral_rpow (Or.inr ⟨h_ne, h_zero_not_mem⟩)
  have h_eq : -p + 1 = 1 - p := by ring
  rw [h_eq] at h_int
  exact h_int

/--
Evaluates the proper integral of `x ^ (-1)` on `[a, B]` for `0 < a` and `a ≤ B`.
-/
private lemma integral_rpow_neg_one
    (a B : ℝ)
    (ha : 0 < a)
    (hB : a ≤ B) :
    ∫ x in a..B, x ^ (-1 : ℝ) = Real.log B - Real.log a := by
  have h_zero_not_mem : (0 : ℝ) ∉ Set.uIcc a B := by
    rw [Set.uIcc_of_le hB]
    intro h0
    linarith [h0.1]
  have h_int : ∫ x in a..B, x⁻¹ = Real.log (B / a) := integral_inv h_zero_not_mem
  have h_congr : ∫ x in a..B, x ^ (-1 : ℝ) = ∫ x in a..B, x⁻¹ := by
    apply integral_congr
    intro x _
    exact Real.rpow_neg_one x
  have hB_pos : 0 < B := lt_of_lt_of_le ha hB
  rw [h_congr, h_int, Real.log_div (ne_of_gt hB_pos) (ne_of_gt ha)]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Case 1, Step 2: For `a > 0` and `p > 1`, the improper integral `∫_a^∞ x^(-p) dx` converges to
`a^(1 - p) / (p - 1)`.
-/
theorem canonical_p_integral_atTop_converges
    (p a : ℝ)
    (ha : 0 < a)
    (hp : 1 < p) :
    Tendsto (fun B => ∫ x in a..B, x ^ (-p)) atTop (𝓝 (a ^ (1 - p) / (p - 1))) := by
  have h_ne : p ≠ 1 := ne_of_gt hp
  have h_ev : (fun B => ∫ x in a..B, x ^ (-p)) =ᶠ[atTop]
      (fun B => (a ^ (1 - p) - B ^ (1 - p)) / (p - 1)) := by
    filter_upwards [eventually_ge_atTop a] with B hB
    have h_ftc : ∫ x in a..B, x ^ (-p) = (B ^ (1 - p) - a ^ (1 - p)) / (1 - p) :=
      integral_rpow_neg_ne_one p a B h_ne ha hB
    rw [h_ftc]
    have h_pm : p - 1 ≠ 0 := by linarith
    have h_mp : 1 - p ≠ 0 := by linarith
    field_simp [h_pm, h_mp]
    ring
  rw [tendsto_congr' h_ev]
  have h_exp_neg : 1 - p < 0 := by linarith
  have h_lim_B : Tendsto (fun B : ℝ => B ^ (1 - p)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith : 0 < -(1 - p))
      |> (by simpa only [neg_neg] using ·)
  have h_sub : Tendsto (fun B : ℝ => a ^ (1 - p) - B ^ (1 - p)) atTop (𝓝 (a ^ (1 - p) - 0)) :=
    tendsto_const_nhds.sub h_lim_B
  have h_div : Tendsto (fun B : ℝ => (a ^ (1 - p) - B ^ (1 - p)) / (p - 1))
      atTop (𝓝 ((a ^ (1 - p) - 0) / (p - 1))) :=
    h_sub.div_const (p - 1)
  simpa only [sub_zero] using h_div

/--
Case 1, Step 3: For `a > 0` and `p < 1`, the improper integral `∫_a^∞ x^(-p) dx` diverges to `+∞`.
-/
theorem canonical_p_integral_atTop_diverges_lt
    (p a : ℝ)
    (ha : 0 < a)
    (hp : p < 1) :
    Tendsto (fun B => ∫ x in a..B, x ^ (-p)) atTop atTop := by
  have h_ne : p ≠ 1 := ne_of_lt hp
  have h_ev : (fun B => ∫ x in a..B, x ^ (-p)) =ᶠ[atTop]
      (fun B => (B ^ (1 - p) - a ^ (1 - p)) / (1 - p)) := by
    filter_upwards [eventually_ge_atTop a] with B hB
    exact integral_rpow_neg_ne_one p a B h_ne ha hB
  rw [tendsto_congr' h_ev]
  have h_beta_pos : 0 < 1 - p := by linarith
  have h_lim_B : Tendsto (fun B : ℝ => B ^ (1 - p)) atTop atTop :=
    tendsto_rpow_atTop h_beta_pos
  have h_sub : Tendsto (fun B : ℝ => B ^ (1 - p) - a ^ (1 - p)) atTop atTop :=
    h_lim_B.atTop_add tendsto_const_nhds
  exact h_sub.atTop_div_const h_beta_pos

/--
Case 1, Step 4: For `a > 0` and `p = 1`, the improper integral `∫_a^∞ x^(-1) dx` diverges to `+∞`.
-/
theorem canonical_p_integral_atTop_diverges_eq
    (a : ℝ)
    (ha : 0 < a) :
    Tendsto (fun B => ∫ x in a..B, x ^ (-1 : ℝ)) atTop atTop := by
  have h_ev : (fun B => ∫ x in a..B, x ^ (-1 : ℝ)) =ᶠ[atTop]
      (fun B => Real.log B - Real.log a) := by
    filter_upwards [eventually_ge_atTop a] with B hB
    exact integral_rpow_neg_one a B ha hB
  rw [tendsto_congr' h_ev]
  exact Real.tendsto_log_atTop.atTop_add tendsto_const_nhds

/--
Case 1 combined: For `a > 0`, the improper integral `∫_a^∞ x^(-p) dx` converges if and only if
`p > 1`.
-/
theorem canonical_p_integral_atTop_iff
    (p a : ℝ)
    (ha : 0 < a) :
    (∃ L : ℝ, Tendsto (fun B => ∫ x in a..B, x ^ (-p)) atTop (𝓝 L)) ↔ 1 < p := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra h_not
    push Not at h_not
    rcases lt_or_eq_of_le h_not with hp_lt | rfl
    · have h_div : Tendsto (fun B => ∫ x in a..B, x ^ (-p)) atTop atTop :=
        canonical_p_integral_atTop_diverges_lt p a ha hp_lt
      exact not_tendsto_nhds_of_tendsto_atTop h_div L hL
    · have h_div : Tendsto (fun B => ∫ x in a..B, x ^ (-1 : ℝ)) atTop atTop :=
        canonical_p_integral_atTop_diverges_eq a ha
      exact not_tendsto_nhds_of_tendsto_atTop h_div L hL
  · intro hp
    exact ⟨a ^ (1 - p) / (p - 1), canonical_p_integral_atTop_converges p a ha hp⟩

/--
Case 2, Step 2: For `b > 0` and `p < 1`, the improper integral `∫_0^b x^(-p) dx` converges to
`b^(1 - p) / (1 - p)`.
-/
theorem canonical_p_integral_zero_converges
    (p b : ℝ)
    (hb : 0 < b)
    (hp : p < 1) :
    Tendsto (fun ε => ∫ x in ε..b, x ^ (-p)) (𝓝[>] 0) (𝓝 (b ^ (1 - p) / (1 - p))) := by
  have h_ne : p ≠ 1 := ne_of_lt hp
  have h_ev : (fun ε => ∫ x in ε..b, x ^ (-p)) =ᶠ[𝓝[>] 0]
      (fun ε => (b ^ (1 - p) - ε ^ (1 - p)) / (1 - p)) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
    exact integral_rpow_neg_ne_one p ε b h_ne hε.1 (le_of_lt hε.2)
  rw [tendsto_congr' h_ev]
  have h_beta_pos : 0 < 1 - p := by linarith
  have h_lim_eps : Tendsto (fun ε : ℝ => ε ^ (1 - p)) (𝓝[>] 0) (𝓝 0) := by
    have h_cont : Tendsto (fun ε : ℝ => ε ^ (1 - p)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 - p))) :=
      (Real.continuousAt_rpow_const 0 (1 - p) (Or.inr (le_of_lt h_beta_pos))).tendsto
    rw [Real.zero_rpow (ne_of_gt h_beta_pos)] at h_cont
    exact h_cont.mono_left nhdsWithin_le_nhds
  have h_sub : Tendsto (fun ε : ℝ => b ^ (1 - p) - ε ^ (1 - p)) (𝓝[>] 0) (𝓝 (b ^ (1 - p) - 0)) :=
    tendsto_const_nhds.sub h_lim_eps
  have h_div : Tendsto (fun ε : ℝ => (b ^ (1 - p) - ε ^ (1 - p)) / (1 - p))
      (𝓝[>] 0) (𝓝 ((b ^ (1 - p) - 0) / (1 - p))) :=
    h_sub.div_const (1 - p)
  simpa only [sub_zero] using h_div

/--
Case 2, Step 3: For `b > 0` and `p > 1`, the improper integral `∫_0^b x^(-p) dx` diverges to `+∞`.
-/
theorem canonical_p_integral_zero_diverges_gt
    (p b : ℝ)
    (hb : 0 < b)
    (hp : 1 < p) :
    Tendsto (fun ε => ∫ x in ε..b, x ^ (-p)) (𝓝[>] 0) atTop := by
  have h_ne : p ≠ 1 := ne_of_gt hp
  have h_alpha_pos : 0 < p - 1 := by linarith
  have h_ev : (fun ε => ∫ x in ε..b, x ^ (-p)) =ᶠ[𝓝[>] 0]
      (fun ε => ((ε ^ (p - 1))⁻¹ - (b ^ (p - 1))⁻¹) / (p - 1)) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
    have h_ftc : ∫ x in ε..b, x ^ (-p) = (b ^ (1 - p) - ε ^ (1 - p)) / (1 - p) :=
      integral_rpow_neg_ne_one p ε b h_ne hε.1 (le_of_lt hε.2)
    rw [h_ftc]
    have h_exp : 1 - p = -(p - 1) := by ring
    rw [h_exp, Real.rpow_neg (le_of_lt hb), Real.rpow_neg (le_of_lt hε.1)]
    have h_pm : p - 1 ≠ 0 := by linarith
    have h_mp : -(p - 1) ≠ 0 := by linarith
    field_simp [h_pm, h_mp]
    ring
  rw [tendsto_congr' h_ev]
  have h_rpow_zero : Tendsto (fun ε : ℝ => ε ^ (p - 1)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h_cont : Tendsto (fun ε : ℝ => ε ^ (p - 1)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (p - 1))) :=
        (Real.continuousAt_rpow_const 0 (p - 1) (Or.inr (le_of_lt h_alpha_pos))).tendsto
      rw [Real.zero_rpow (ne_of_gt h_alpha_pos)] at h_cont
      exact h_cont.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.rpow_pos_of_pos hε (p - 1)
  have h_inv_atTop : Tendsto (fun ε : ℝ => (ε ^ (p - 1))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp h_rpow_zero
  have h_sub : Tendsto (fun ε : ℝ => (ε ^ (p - 1))⁻¹ - (b ^ (p - 1))⁻¹) (𝓝[>] 0) atTop :=
    h_inv_atTop.atTop_add tendsto_const_nhds
  exact h_sub.atTop_div_const h_alpha_pos

/--
Case 2, Step 4: For `b > 0` and `p = 1`, the improper integral `∫_0^b x^(-1) dx` diverges to `+∞`.
-/
theorem canonical_p_integral_zero_diverges_eq
    (b : ℝ)
    (hb : 0 < b) :
    Tendsto (fun ε => ∫ x in ε..b, x ^ (-1 : ℝ)) (𝓝[>] 0) atTop := by
  have h_ev : (fun ε => ∫ x in ε..b, x ^ (-1 : ℝ)) =ᶠ[𝓝[>] 0]
      (fun ε => Real.log b + (-Real.log ε)) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with ε hε
    have h_ftc : ∫ x in ε..b, x ^ (-1 : ℝ) = Real.log b - Real.log ε :=
      integral_rpow_neg_one ε b hε.1 (le_of_lt hε.2)
    rw [h_ftc]
    ring
  rw [tendsto_congr' h_ev]
  have h_neg_log : Tendsto (fun ε : ℝ => -Real.log ε) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  exact tendsto_const_nhds.add_atTop h_neg_log

/--
Case 2 combined: For `b > 0`, the improper integral `∫_0^b x^(-p) dx` converges if and only if
`p < 1`.
-/
theorem canonical_p_integral_zero_iff
    (p b : ℝ)
    (hb : 0 < b) :
    (∃ L : ℝ, Tendsto (fun ε => ∫ x in ε..b, x ^ (-p)) (𝓝[>] 0) (𝓝 L)) ↔ p < 1 := by
  constructor
  · rintro ⟨L, hL⟩
    by_contra h_not
    push Not at h_not
    rcases lt_or_eq_of_le h_not with hp_gt | rfl
    · have h_div : Tendsto (fun ε => ∫ x in ε..b, x ^ (-p)) (𝓝[>] 0) atTop :=
        canonical_p_integral_zero_diverges_gt p b hb hp_gt
      exact not_tendsto_nhds_of_tendsto_atTop h_div L hL
    · have h_div : Tendsto (fun ε => ∫ x in ε..b, x ^ (-1 : ℝ)) (𝓝[>] 0) atTop :=
        canonical_p_integral_zero_diverges_eq b hb
      exact not_tendsto_nhds_of_tendsto_atTop h_div L hL
  · intro hp
    exact ⟨b ^ (1 - p) / (1 - p), canonical_p_integral_zero_converges p b hb hp⟩

/--
Case 3, Step 1: Change of variables identity reducing `∫_a^B (x * (ln x)^p)⁻¹ dx` to
`∫_{ln a}^{ln B} u^(-p) du` for `a > 1` and `B ≥ a`.
-/
theorem log_p_integral_change_of_variables
    (p a B : ℝ)
    (ha : 1 < a)
    (hB : a ≤ B) :
    ∫ x in a..B, (x * (Real.log x) ^ p)⁻¹ = ∫ u in Real.log a..Real.log B, u ^ (-p) := by
  have h_deriv : ∀ x ∈ Set.uIcc a B, HasDerivAt Real.log x⁻¹ x := by
    intro x hx
    rw [Set.uIcc_of_le hB] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    exact Real.hasDerivAt_log (ne_of_gt hx_pos)
  have h_cont_deriv : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a B) := by
    rw [Set.uIcc_of_le hB]
    intro x hx
    have hx_pos : 0 < x := by linarith [hx.1]
    exact (continuousAt_inv₀ (ne_of_gt hx_pos)).continuousWithinAt
  have h_cont_u : ContinuousOn (fun u : ℝ => u ^ (-p)) (Real.log '' Set.uIcc a B) := by
    rintro u ⟨x, hx, rfl⟩
    rw [Set.uIcc_of_le hB] at hx
    have hx_gt_one : 1 < x := by linarith [hx.1]
    have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt_one
    exact (ContinuousAt.rpow continuousAt_id continuousAt_const
      (Or.inl (ne_of_gt hlog_pos))).continuousWithinAt
  have h_cov := integral_comp_mul_deriv' h_deriv h_cont_deriv h_cont_u
  have h_congr : ∫ x in a..B, (x * (Real.log x) ^ p)⁻¹ =
      ∫ x in a..B, (Real.log x) ^ (-p) * x⁻¹ := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hB] at hx
    have hx_pos : 0 < x := by linarith [hx.1]
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith [hx.1])
    dsimp only
    rw [Real.rpow_neg (le_of_lt hlog_pos), mul_inv, mul_comm]
  rw [h_congr]
  exact h_cov

/--
Case 3, Step 2 (Convergent case): For `a > 1` and `p > 1`, the improper integral
`∫_a^∞ (x * (ln x)^p)⁻¹ dx` converges to `(ln a)^(1 - p) / (p - 1)`.
-/
theorem log_p_integral_atTop_converges
    (p a : ℝ)
    (ha : 1 < a)
    (hp : 1 < p) :
    Tendsto (fun B => ∫ x in a..B, (x * (Real.log x) ^ p)⁻¹)
      atTop (𝓝 ((Real.log a) ^ (1 - p) / (p - 1))) := by
  have h_loga_pos : 0 < Real.log a := Real.log_pos ha
  have h_ev : (fun B => ∫ x in a..B, (x * (Real.log x) ^ p)⁻¹) =ᶠ[atTop]
      (fun B => ∫ u in Real.log a..Real.log B, u ^ (-p)) := by
    filter_upwards [eventually_ge_atTop a] with B hB
    exact log_p_integral_change_of_variables p a B ha hB
  rw [tendsto_congr' h_ev]
  exact (canonical_p_integral_atTop_converges p (Real.log a) h_loga_pos hp).comp
    Real.tendsto_log_atTop

/--
Case 3, Step 2 (Divergent case): For `a > 1` and `p ≤ 1`, the improper integral
`∫_a^∞ (x * (ln x)^p)⁻¹ dx` diverges to `+∞`.
-/
theorem log_p_integral_atTop_diverges
    (p a : ℝ)
    (ha : 1 < a)
    (hp : p ≤ 1) :
    Tendsto (fun B => ∫ x in a..B, (x * (Real.log x) ^ p)⁻¹) atTop atTop := by
  have h_loga_pos : 0 < Real.log a := Real.log_pos ha
  have h_ev : (fun B => ∫ x in a..B, (x * (Real.log x) ^ p)⁻¹) =ᶠ[atTop]
      (fun B => ∫ u in Real.log a..Real.log B, u ^ (-p)) := by
    filter_upwards [eventually_ge_atTop a] with B hB
    exact log_p_integral_change_of_variables p a B ha hB
  rw [tendsto_congr' h_ev]
  rcases lt_or_eq_of_le hp with hp_lt | rfl
  · exact (canonical_p_integral_atTop_diverges_lt p (Real.log a) h_loga_pos hp_lt).comp
      Real.tendsto_log_atTop
  · exact (canonical_p_integral_atTop_diverges_eq (Real.log a) h_loga_pos).comp
      Real.tendsto_log_atTop

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of all three canonical p-integral cases are jointly satisfiable
by explicit concrete parameters.
-/
lemma canonical_p_integrals_witness :
    ∃ (p₁ p₂ a₁ b a₃ : ℝ),
      0 < a₁ ∧ 1 < p₁ ∧
      0 < b ∧ p₂ < 1 ∧
      1 < a₃ := by
  exact ⟨2, 1 / 2, 1, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.canonical_p_integral_atTop_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integral_atTop_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.canonical_p_integral_atTop_diverges_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integral_atTop_diverges_lt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.canonical_p_integral_atTop_diverges_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integral_atTop_diverges_eq

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.canonical_p_integral_atTop_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integral_atTop_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.canonical_p_integral_zero_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integral_zero_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.canonical_p_integral_zero_diverges_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integral_zero_diverges_gt

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.canonical_p_integral_zero_diverges_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integral_zero_diverges_eq

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.canonical_p_integral_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integral_zero_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.log_p_integral_change_of_variables' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms log_p_integral_change_of_variables

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.log_p_integral_atTop_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms log_p_integral_atTop_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.log_p_integral_atTop_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms log_p_integral_atTop_diverges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.canonical_p_integrals_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_p_integrals_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
