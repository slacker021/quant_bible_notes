-- Zone 1: Targeted Imports
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Direct and Limit Comparison Tests for Improper Integrals
# Markdown Proof: [[Proof of the Direct and Limit Comparison Tests for Improper Integrals]]
# Primary Source: Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Ch. 6
  (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Proper Riemann integrability on compact intervals `[a, B]` is expressed via Mathlib's
  `IntervalIntegrable f volume a B`, and improper integrals over `[a, ∞)` are expressed
  via `Filter.Tendsto` of the accumulation function `fun B => ∫ x in a..B, f x` as
  `B → atTop`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter Topology MeasureTheory intervalIntegral

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that for a non-negative function that is interval-integrable on `[a, B]`
for every `B ≥ a`, its accumulation function `B ↦ ∫ x in a..B, f x` is
monotonically non-decreasing on `[a, ∞)`.
-/
private lemma accumulation_monotone_of_nonneg
    {a : ℝ} {f : ℝ → ℝ}
    (h_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (h_nonneg : ∀ x ≥ a, 0 ≤ f x) :
    MonotoneOn (fun B => ∫ x in a..B, f x) (Set.Ici a) := by
  intro B₁ hB₁ B₂ hB₂ h_le
  have h_split :
      (∫ x in a..B₁, f x) + (∫ x in B₁..B₂, f x) = ∫ x in a..B₂, f x :=
    integral_add_adjacent_intervals
      (h_int B₁ hB₁)
      ((h_int B₂ hB₂).mono_set (by
        rw [Set.uIcc_of_le h_le, Set.uIcc_of_le hB₂]
        exact Set.Icc_subset_Icc hB₁ le_rfl))
  have h_tail_nonneg : 0 ≤ ∫ x in B₁..B₂, f x :=
    integral_nonneg h_le (fun x hx => h_nonneg x (le_trans hB₁ hx.1))
  linarith

/--
Transfers convergence of the accumulation function from `[a, ∞)` to any tail
interval `[x₀, ∞)` with `x₀ ≥ a`, and vice versa.
-/
private lemma tendsto_tail_iff
    {a x₀ : ℝ} {f : ℝ → ℝ}
    (h_ax : a ≤ x₀)
    (h_int : ∀ B ≥ a, IntervalIntegrable f volume a B) :
    (∃ I : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I)) ↔
    (∃ I' : ℝ, Tendsto (fun B => ∫ x in x₀..B, f x) atTop (𝓝 I')) := by
  have h_ev : ∀ᶠ B in atTop,
      (∫ x in a..B, f x) = (∫ x in a..x₀, f x) + (∫ x in x₀..B, f x) := by
    filter_upwards [eventually_ge_atTop x₀] with B hB
    exact (integral_add_adjacent_intervals
      (h_int x₀ h_ax)
      ((h_int B (le_trans h_ax hB)).mono_set (by
        rw [Set.uIcc_of_le hB, Set.uIcc_of_le (le_trans h_ax hB)]
        exact Set.Icc_subset_Icc h_ax le_rfl))).symm
  constructor
  · rintro ⟨I, hI⟩
    refine ⟨I - ∫ x in a..x₀, f x, ?_⟩
    have h_sub : Tendsto (fun B => (∫ x in a..B, f x) - ∫ x in a..x₀, f x) atTop
        (𝓝 (I - ∫ x in a..x₀, f x)) :=
      hI.sub tendsto_const_nhds
    refine h_sub.congr' ?_
    filter_upwards [h_ev] with B hB
    linarith
  · rintro ⟨I', hI'⟩
    refine ⟨(∫ x in a..x₀, f x) + I', ?_⟩
    have h_add : Tendsto (fun B => (∫ x in a..x₀, f x) + ∫ x in x₀..B, f x) atTop
        (𝓝 ((∫ x in a..x₀, f x) + I')) :=
      tendsto_const_nhds.add hI'
    exact h_add.congr' (h_ev.mono (fun _ hB => hB.symm))

/--
Transfers divergence to `+∞` of the accumulation function from `[a, ∞)` to any
tail interval `[x₀, ∞)` with `x₀ ≥ a`, and vice versa.
-/
private lemma tendsto_atTop_tail_iff
    {a x₀ : ℝ} {f : ℝ → ℝ}
    (h_ax : a ≤ x₀)
    (h_int : ∀ B ≥ a, IntervalIntegrable f volume a B) :
    Tendsto (fun B => ∫ x in a..B, f x) atTop atTop ↔
    Tendsto (fun B => ∫ x in x₀..B, f x) atTop atTop := by
  have h_ev : ∀ᶠ B in atTop,
      (∫ x in a..B, f x) = (∫ x in a..x₀, f x) + (∫ x in x₀..B, f x) := by
    filter_upwards [eventually_ge_atTop x₀] with B hB
    exact (integral_add_adjacent_intervals
      (h_int x₀ h_ax)
      ((h_int B (le_trans h_ax hB)).mono_set (by
        rw [Set.uIcc_of_le hB, Set.uIcc_of_le (le_trans h_ax hB)]
        exact Set.Icc_subset_Icc h_ax le_rfl))).symm
  constructor
  · intro h_div
    rw [tendsto_atTop_atTop] at h_div ⊢
    intro E
    obtain ⟨B₀, hB₀⟩ := h_div (E + ∫ x in a..x₀, f x)
    refine ⟨max B₀ x₀, fun B hB => ?_⟩
    have hB_ge_B₀ : B₀ ≤ B := le_trans (le_max_left B₀ x₀) hB
    have hB_ge_x₀ : x₀ ≤ B := le_trans (le_max_right B₀ x₀) hB
    have h_split :
        (∫ x in a..B, f x) = (∫ x in a..x₀, f x) + (∫ x in x₀..B, f x) :=
      (integral_add_adjacent_intervals
        (h_int x₀ h_ax)
        ((h_int B (le_trans h_ax hB_ge_x₀)).mono_set (by
          rw [Set.uIcc_of_le hB_ge_x₀, Set.uIcc_of_le (le_trans h_ax hB_ge_x₀)]
          exact Set.Icc_subset_Icc h_ax le_rfl))).symm
    linarith [hB₀ B hB_ge_B₀]
  · intro h_div
    rw [tendsto_atTop_atTop] at h_div ⊢
    intro E
    obtain ⟨B₀, hB₀⟩ := h_div (E - ∫ x in a..x₀, f x)
    refine ⟨max B₀ x₀, fun B hB => ?_⟩
    have hB_ge_B₀ : B₀ ≤ B := le_trans (le_max_left B₀ x₀) hB
    have hB_ge_x₀ : x₀ ≤ B := le_trans (le_max_right B₀ x₀) hB
    have h_split :
        (∫ x in a..B, f x) = (∫ x in a..x₀, f x) + (∫ x in x₀..B, f x) :=
      (integral_add_adjacent_intervals
        (h_int x₀ h_ax)
        ((h_int B (le_trans h_ax hB_ge_x₀)).mono_set (by
          rw [Set.uIcc_of_le hB_ge_x₀, Set.uIcc_of_le (le_trans h_ax hB_ge_x₀)]
          exact Set.Icc_subset_Icc h_ax le_rfl))).symm
    linarith [hB₀ B hB_ge_B₀]

-- Zone 5: Primary Target Theorems

section Part1DirectComparison

/--
Part 1, Step 1: Under pointwise domination `0 ≤ f(x) ≤ g(x)` on `[a, ∞)`, the
accumulation functions satisfy `0 ≤ F(B) ≤ G(B)` for every `B ≥ a`, and both
are monotonically non-decreasing on `[a, ∞)`.
-/
theorem direct_comparison_accumulation_mono
    (a : ℝ)
    (f g : ℝ → ℝ)
    (hf_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (hg_int : ∀ B ≥ a, IntervalIntegrable g volume a B)
    (h_nonneg : ∀ x ≥ a, 0 ≤ f x)
    (h_le : ∀ x ≥ a, f x ≤ g x) :
    (∀ B ≥ a, 0 ≤ ∫ x in a..B, f x) ∧
    (∀ B ≥ a, (∫ x in a..B, f x) ≤ ∫ x in a..B, g x) ∧
    MonotoneOn (fun B => ∫ x in a..B, f x) (Set.Ici a) ∧
    MonotoneOn (fun B => ∫ x in a..B, g x) (Set.Ici a) := by
  have hg_nonneg : ∀ x ≥ a, 0 ≤ g x := fun x hx => le_trans (h_nonneg x hx) (h_le x hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    exact integral_nonneg hB (fun x hx => h_nonneg x hx.1)
  · intro B hB
    exact integral_mono_on hB (hf_int B hB) (hg_int B hB) (fun x hx => h_le x hx.1)
  · exact accumulation_monotone_of_nonneg hf_int h_nonneg
  · exact accumulation_monotone_of_nonneg hg_int hg_nonneg

/--
Part 1, Step 2 (Direct Comparison Test, Convergence): If `0 ≤ f(x) ≤ g(x)` on
`[a, ∞)` and the improper integral of `g` converges to `J`, then the improper
integral of `f` converges to some real value `I ≤ J`.
-/
theorem direct_comparison_converges
    (a J : ℝ)
    (f g : ℝ → ℝ)
    (hf_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (hg_int : ∀ B ≥ a, IntervalIntegrable g volume a B)
    (h_nonneg : ∀ x ≥ a, 0 ≤ f x)
    (h_le : ∀ x ≥ a, f x ≤ g x)
    (hg_conv : Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 J)) :
    ∃ I : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I) ∧ I ≤ J := by
  -- Milestone 1: Establish monotonicity and pointwise domination of accumulation functions.
  obtain ⟨_, h_FG, hF_mono, hG_mono⟩ :=
    direct_comparison_accumulation_mono a f g hf_int hg_int h_nonneg h_le
  -- Milestone 2: Bound `G(B)` from above by its limit `J`.
  have hG_bdd : ∀ B ≥ a, (∫ x in a..B, g x) ≤ J := by
    intro B hB
    exact ge_of_tendsto hg_conv (by
      filter_upwards [eventually_ge_atTop B] with B' hB'
      exact hG_mono hB (le_trans hB hB') hB')
  -- Milestone 3: Bound `F(B)` from above by `J` on `[a, ∞)`.
  have hF_bdd : BddAbove (Set.range (fun B : Set.Ici a => ∫ x in a..B.val, f x)) := by
    refine ⟨J, ?_⟩
    rintro _ ⟨B, rfl⟩
    exact le_trans (h_FG B.val B.property) (hG_bdd B.val B.property)
  -- Milestone 4: Apply monotone convergence to `F` on `Set.Ici a`.
  have hF_mono_sub : Monotone (fun B : Set.Ici a => ∫ x in a..B.val, f x) :=
    fun B₁ B₂ h_ord => hF_mono B₁.property B₂.property h_ord
  let I : ℝ := ⨆ B : Set.Ici a, ∫ x in a..B.val, f x
  have hF_conv_sub : Tendsto (fun B : Set.Ici a => ∫ x in a..B.val, f x) atTop (𝓝 I) :=
    tendsto_atTop_ciSup hF_mono_sub hF_bdd
  have hF_conv : Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I) := by
    rw [Metric.tendsto_atTop] at hF_conv_sub ⊢
    intro ε hε
    obtain ⟨B₀, hB₀⟩ := hF_conv_sub ε hε
    refine ⟨B₀.val, fun B hB => ?_⟩
    have h_mem : B ∈ Set.Ici a := le_trans B₀.property hB
    exact hB₀ ⟨B, h_mem⟩ hB
  -- Milestone 5: Pass to the limit in `F(B) ≤ G(B)` to obtain `I ≤ J`.
  have h_I_le_J : I ≤ J :=
    le_of_tendsto_of_tendsto hF_conv hg_conv (by
      filter_upwards [eventually_ge_atTop a] with B hB
      exact h_FG B hB)
  exact ⟨I, hF_conv, h_I_le_J⟩

/--
Part 1, Step 3 (Direct Comparison Test, Divergence): If `0 ≤ f(x) ≤ g(x)` on
`[a, ∞)` and the improper integral of `f` diverges to `+∞`, then the improper
integral of `g` diverges to `+∞`.
-/
theorem direct_comparison_diverges
    (a : ℝ)
    (f g : ℝ → ℝ)
    (hf_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (hg_int : ∀ B ≥ a, IntervalIntegrable g volume a B)
    (h_nonneg : ∀ x ≥ a, 0 ≤ f x)
    (h_le : ∀ x ≥ a, f x ≤ g x)
    (hf_div : Tendsto (fun B => ∫ x in a..B, f x) atTop atTop) :
    Tendsto (fun B => ∫ x in a..B, g x) atTop atTop := by
  obtain ⟨_, h_FG, _, _⟩ :=
    direct_comparison_accumulation_mono a f g hf_int hg_int h_nonneg h_le
  rw [tendsto_atTop_atTop] at hf_div ⊢
  intro E
  obtain ⟨B₀, hB₀⟩ := hf_div E
  refine ⟨max B₀ a, fun B hB => ?_⟩
  have hB_ge_B₀ : B₀ ≤ B := le_trans (le_max_left B₀ a) hB
  have hB_ge_a : a ≤ B := le_trans (le_max_right B₀ a) hB
  exact le_trans (hB₀ B hB_ge_B₀) (h_FG B hB_ge_a)

end Part1DirectComparison

section Part2LimitComparison

/--
Part 2, Step 1 (Limit Comparison Test, `0 < L < ∞`): If `f, g > 0` on `[a, ∞)`
and `f(x) / g(x) → L` with `L > 0`, then the improper integrals of `f` and `g`
converge or diverge together.
-/
theorem limit_comparison_pos_finite
    (a L : ℝ)
    (f g : ℝ → ℝ)
    (hf_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (hg_int : ∀ B ≥ a, IntervalIntegrable g volume a B)
    (hf_pos : ∀ x ≥ a, 0 < f x)
    (hg_pos : ∀ x ≥ a, 0 < g x)
    (hL_pos : 0 < L)
    (h_lim : Tendsto (fun x => f x / g x) atTop (𝓝 L)) :
    (∃ J : ℝ, Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 J)) ↔
    (∃ I : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I)) := by
  -- Milestone 1: Apply the limit definition with `ε = L / 2 > 0`.
  have h_eps : 0 < L / 2 := by linarith
  obtain ⟨x₁, hx₁⟩ := (Metric.tendsto_atTop.mp h_lim) (L / 2) h_eps
  let x₀ : ℝ := max x₁ a
  have h_ax₀ : a ≤ x₀ := le_max_right x₁ a
  -- Milestone 2: Derive the two-sided comparison `(L / 2) g(x) < f(x) < (3 L / 2) g(x)`.
  have h_bounds : ∀ x ≥ x₀, (L / 2) * g x < f x ∧ f x < (3 * L / 2) * g x := by
    intro x hx
    have hx_ge_x₁ : x₁ ≤ x := le_trans (le_max_left x₁ a) hx
    have hx_ge_a : a ≤ x := le_trans h_ax₀ hx
    have h_dist : |f x / g x - L| < L / 2 := by
      simpa [Real.dist_eq] using hx₁ x hx_ge_x₁
    have h_abs := abs_lt.mp h_dist
    have h_gx : 0 < g x := hg_pos x hx_ge_a
    have h_low : L / 2 < f x / g x := by linarith [h_abs.1]
    have h_high : f x / g x < 3 * L / 2 := by linarith [h_abs.2]
    constructor
    · calc
        (L / 2) * g x < (f x / g x) * g x := mul_lt_mul_of_pos_right h_low h_gx
        _ = f x := div_mul_cancel₀ (f x) (ne_of_gt h_gx)
    · calc
        f x = (f x / g x) * g x := (div_mul_cancel₀ (f x) (ne_of_gt h_gx)).symm
        _ < (3 * L / 2) * g x := mul_lt_mul_of_pos_right h_high h_gx
  have hf_tail_int : ∀ B ≥ x₀, IntervalIntegrable f volume x₀ B := fun B hB =>
    (hf_int B (le_trans h_ax₀ hB)).mono_set (by
      rw [Set.uIcc_of_le hB, Set.uIcc_of_le (le_trans h_ax₀ hB)]
      exact Set.Icc_subset_Icc h_ax₀ le_rfl)
  have hg_tail_int : ∀ B ≥ x₀, IntervalIntegrable g volume x₀ B := fun B hB =>
    (hg_int B (le_trans h_ax₀ hB)).mono_set (by
      rw [Set.uIcc_of_le hB, Set.uIcc_of_le (le_trans h_ax₀ hB)]
      exact Set.Icc_subset_Icc h_ax₀ le_rfl)
  constructor
  · -- Direction 1: Convergence of `g` implies convergence of `f`.
    intro hg_conv
    obtain ⟨J', hJ'⟩ := (tendsto_tail_iff h_ax₀ hg_int).mp hg_conv
    have hg_scaled_conv :
        Tendsto (fun B => ∫ x in x₀..B, (3 * L / 2) * g x) atTop (𝓝 ((3 * L / 2) * J')) := by
      simpa [intervalIntegral.integral_const_mul] using tendsto_const_nhds.mul hJ'
    obtain ⟨I', hI', _⟩ := direct_comparison_converges x₀ ((3 * L / 2) * J')
      f (fun x => (3 * L / 2) * g x)
      hf_tail_int
      (fun B hB => (hg_tail_int B hB).const_mul (3 * L / 2))
      (fun x hx => le_of_lt (hf_pos x (le_trans h_ax₀ hx)))
      (fun x hx => le_of_lt (h_bounds x hx).2)
      hg_scaled_conv
    exact (tendsto_tail_iff h_ax₀ hf_int).mpr ⟨I', hI'⟩
  · -- Direction 2: Convergence of `f` implies convergence of `g`.
    intro hf_conv
    obtain ⟨I', hI'⟩ := (tendsto_tail_iff h_ax₀ hf_int).mp hf_conv
    have hf_scaled_conv :
        Tendsto (fun B => ∫ x in x₀..B, (2 / L) * f x) atTop (𝓝 ((2 / L) * I')) := by
      simpa [intervalIntegral.integral_const_mul] using tendsto_const_nhds.mul hI'
    obtain ⟨J', hJ', _⟩ := direct_comparison_converges x₀ ((2 / L) * I')
      g (fun x => (2 / L) * f x)
      hg_tail_int
      (fun B hB => (hf_tail_int B hB).const_mul (2 / L))
      (fun x hx => le_of_lt (hg_pos x (le_trans h_ax₀ hx)))
      (fun x hx => by
        have h_low := (h_bounds x hx).1
        have h_L_ne : L ≠ 0 := ne_of_gt hL_pos
        have h_mul : (2 / L) * ((L / 2) * g x) ≤ (2 / L) * f x :=
          mul_le_mul_of_nonneg_left (le_of_lt h_low) (by positivity)
        have h_cancel : (2 / L) * ((L / 2) * g x) = g x := by
          field_simp [h_L_ne]
        linarith)
      hf_scaled_conv
    exact (tendsto_tail_iff h_ax₀ hg_int).mpr ⟨J', hJ'⟩

/--
Part 2, Step 2 (Limit Comparison Test, `L = 0`): If `f, g > 0` on `[a, ∞)`,
`f(x) / g(x) → 0`, and the improper integral of `g` converges, then the improper
integral of `f` converges.
-/
theorem limit_comparison_zero
    (a J : ℝ)
    (f g : ℝ → ℝ)
    (hf_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (hg_int : ∀ B ≥ a, IntervalIntegrable g volume a B)
    (hf_pos : ∀ x ≥ a, 0 < f x)
    (hg_pos : ∀ x ≥ a, 0 < g x)
    (h_lim : Tendsto (fun x => f x / g x) atTop (𝓝 0))
    (hg_conv : Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 J)) :
    ∃ I : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I) := by
  obtain ⟨x₁, hx₁⟩ := (Metric.tendsto_atTop.mp h_lim) 1 one_pos
  let x₀ : ℝ := max x₁ a
  have h_ax₀ : a ≤ x₀ := le_max_right x₁ a
  have h_le : ∀ x ≥ x₀, f x ≤ g x := by
    intro x hx
    have hx_ge_x₁ : x₁ ≤ x := le_trans (le_max_left x₁ a) hx
    have hx_ge_a : a ≤ x := le_trans h_ax₀ hx
    have h_dist : |f x / g x| < 1 := by
      have h_raw := hx₁ x hx_ge_x₁
      rwa [Real.dist_eq, sub_zero] at h_raw
    have h_ratio_lt : f x / g x < 1 := (abs_lt.mp h_dist).2
    have h_gx : 0 < g x := hg_pos x hx_ge_a
    calc
      f x = (f x / g x) * g x := (div_mul_cancel₀ (f x) (ne_of_gt h_gx)).symm
      _ ≤ 1 * g x := mul_le_mul_of_nonneg_right (le_of_lt h_ratio_lt) (le_of_lt h_gx)
      _ = g x := one_mul (g x)
  have hf_tail_int : ∀ B ≥ x₀, IntervalIntegrable f volume x₀ B := fun B hB =>
    (hf_int B (le_trans h_ax₀ hB)).mono_set (by
      rw [Set.uIcc_of_le hB, Set.uIcc_of_le (le_trans h_ax₀ hB)]
      exact Set.Icc_subset_Icc h_ax₀ le_rfl)
  have hg_tail_int : ∀ B ≥ x₀, IntervalIntegrable g volume x₀ B := fun B hB =>
    (hg_int B (le_trans h_ax₀ hB)).mono_set (by
      rw [Set.uIcc_of_le hB, Set.uIcc_of_le (le_trans h_ax₀ hB)]
      exact Set.Icc_subset_Icc h_ax₀ le_rfl)
  obtain ⟨J', hJ'⟩ := (tendsto_tail_iff h_ax₀ hg_int).mp ⟨J, hg_conv⟩
  obtain ⟨I', hI', _⟩ := direct_comparison_converges x₀ J' f g
    hf_tail_int hg_tail_int
    (fun x hx => le_of_lt (hf_pos x (le_trans h_ax₀ hx)))
    h_le hJ'
  exact (tendsto_tail_iff h_ax₀ hf_int).mpr ⟨I', hI'⟩

/--
Part 2, Step 3 (Limit Comparison Test, `L = +∞`): If `f, g > 0` on `[a, ∞)`,
`f(x) / g(x) → +∞`, and the improper integral of `g` diverges to `+∞`, then
the improper integral of `f` diverges to `+∞`.
-/
theorem limit_comparison_top
    (a : ℝ)
    (f g : ℝ → ℝ)
    (hf_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (hg_int : ∀ B ≥ a, IntervalIntegrable g volume a B)
    (hg_pos : ∀ x ≥ a, 0 < g x)
    (h_lim : Tendsto (fun x => f x / g x) atTop atTop)
    (hg_div : Tendsto (fun B => ∫ x in a..B, g x) atTop atTop) :
    Tendsto (fun B => ∫ x in a..B, f x) atTop atTop := by
  obtain ⟨x₁, hx₁⟩ := (tendsto_atTop_atTop.mp h_lim) 1
  let x₀ : ℝ := max x₁ a
  have h_ax₀ : a ≤ x₀ := le_max_right x₁ a
  have h_le : ∀ x ≥ x₀, g x ≤ f x := by
    intro x hx
    have hx_ge_x₁ : x₁ ≤ x := le_trans (le_max_left x₁ a) hx
    have hx_ge_a : a ≤ x := le_trans h_ax₀ hx
    have h_ratio : 1 ≤ f x / g x := hx₁ x hx_ge_x₁
    have h_gx : 0 < g x := hg_pos x hx_ge_a
    calc
      g x = 1 * g x := (one_mul (g x)).symm
      _ ≤ (f x / g x) * g x := mul_le_mul_of_nonneg_right h_ratio (le_of_lt h_gx)
      _ = f x := div_mul_cancel₀ (f x) (ne_of_gt h_gx)
  have hf_tail_int : ∀ B ≥ x₀, IntervalIntegrable f volume x₀ B := fun B hB =>
    (hf_int B (le_trans h_ax₀ hB)).mono_set (by
      rw [Set.uIcc_of_le hB, Set.uIcc_of_le (le_trans h_ax₀ hB)]
      exact Set.Icc_subset_Icc h_ax₀ le_rfl)
  have hg_tail_int : ∀ B ≥ x₀, IntervalIntegrable g volume x₀ B := fun B hB =>
    (hg_int B (le_trans h_ax₀ hB)).mono_set (by
      rw [Set.uIcc_of_le hB, Set.uIcc_of_le (le_trans h_ax₀ hB)]
      exact Set.Icc_subset_Icc h_ax₀ le_rfl)
  have hg_tail_div : Tendsto (fun B => ∫ x in x₀..B, g x) atTop atTop :=
    (tendsto_atTop_tail_iff h_ax₀ hg_int).mp hg_div
  have hf_tail_div : Tendsto (fun B => ∫ x in x₀..B, f x) atTop atTop :=
    direct_comparison_diverges x₀ g f hg_tail_int hf_tail_int
      (fun x hx => le_of_lt (hg_pos x (le_trans h_ax₀ hx)))
      h_le hg_tail_div
  exact (tendsto_atTop_tail_iff h_ax₀ hf_int).mpr hf_tail_div

end Part2LimitComparison

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `direct_comparison_converges` are jointly
satisfiable by the non-constant functions `f(x) = 1 / x²` and `g(x) = 2 / x²`
on `[1, ∞)`.
-/
lemma direct_comparison_converges_witness :
    ∃ (a J : ℝ) (f g : ℝ → ℝ),
      (∀ B ≥ a, IntervalIntegrable f volume a B) ∧
      (∀ B ≥ a, IntervalIntegrable g volume a B) ∧
      (∀ x ≥ a, 0 ≤ f x) ∧
      (∀ x ≥ a, f x ≤ g x) ∧
      Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 J) ∧
      (∃ x₁ ≥ a, ∃ x₂ ≥ a, f x₁ ≠ f x₂) := by
  let f : ℝ → ℝ := fun x => x ^ (-2 : ℝ)
  let g : ℝ → ℝ := fun x => 2 * x ^ (-2 : ℝ)
  have hf_int : ∀ B ≥ (1 : ℝ), IntervalIntegrable f volume 1 B := by
    intro B hB
    exact intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [Set.uIcc_of_le hB]
      intro h0
      linarith [h0.1]))
  refine ⟨1, 2, f, g, hf_int, fun B hB => (hf_int B hB).const_mul 2, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hx_pos : 0 < x := by linarith
    exact le_of_lt (Real.rpow_pos_of_pos hx_pos _)
  · intro x hx
    have hx_pos : 0 < x := by linarith
    have h_pos : 0 ≤ x ^ (-2 : ℝ) := le_of_lt (Real.rpow_pos_of_pos hx_pos _)
    dsimp [f, g]
    linarith
  · have h_ev : ∀ᶠ B in atTop, (∫ x in (1 : ℝ)..B, g x) = 2 * (1 - B ^ (-1 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with B hB
      have h_calc : ∫ x in (1 : ℝ)..B, x ^ (-2 : ℝ) =
          (B ^ ((-2 : ℝ) + 1) - (1 : ℝ) ^ ((-2 : ℝ) + 1)) / ((-2 : ℝ) + 1) := by
        exact integral_rpow (Or.inr ⟨by norm_num, by
          rw [Set.uIcc_of_le hB]
          intro h0
          linarith [h0.1]⟩)
      dsimp [g]
      rw [intervalIntegral.integral_const_mul, h_calc]
      norm_num
      ring
    have h_lim_B : Tendsto (fun B : ℝ => B ^ (-1 : ℝ)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop one_pos
    have h_rhs : Tendsto (fun B : ℝ => 2 * (1 - B ^ (-1 : ℝ))) atTop (𝓝 2) := by
      have h_sub : Tendsto (fun B : ℝ => 1 - B ^ (-1 : ℝ)) atTop (𝓝 (1 - 0)) :=
        (tendsto_const_nhds (x := (1 : ℝ))).sub h_lim_B
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h_sub
    exact h_rhs.congr' (h_ev.mono (fun _ hB => hB.symm))
  · refine ⟨1, le_rfl, 2, by norm_num, ?_⟩
    dsimp [f]
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.direct_comparison_accumulation_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_comparison_accumulation_mono

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.direct_comparison_converges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_comparison_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.direct_comparison_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_comparison_diverges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.limit_comparison_pos_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limit_comparison_pos_finite

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.limit_comparison_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limit_comparison_zero

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.limit_comparison_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limit_comparison_top

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.direct_comparison_converges_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_comparison_converges_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
