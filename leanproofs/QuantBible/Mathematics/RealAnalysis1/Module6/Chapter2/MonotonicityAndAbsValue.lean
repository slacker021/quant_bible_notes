import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 2
# Target: Theorems 1-5: Monotonicity and the Absolute Value Integral Inequality
# Markdown Proof: [[Proof of Monotonicity and the Absolute Value Integral Inequality]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 6.12 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The classical Riemann integrability predicate `f ∈ ℛ[a, b]` is expressed using
  Mathlib's canonical `IntervalIntegrable f MeasureTheory.volume a b`.
  In Theorem 2, the strict interval inequality `a < b` is stated explicitly so
  that the subinterval `[u, v] = [a, b] ∩ [x₀ - δ/2, x₀ + δ/2]` has positive length.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

open MeasureTheory Set

-- Zone 5: Primary Target Theorems (Multi-Theorem Sequential Sections)

section Theorem1

/--
Non-negativity of the interval integral: if `a ≤ b` and `f` is non-negative on
`[a, b]`, then `∫ x in a..b, f x ≥ 0`.
-/
theorem integral_nonneg_of_nonneg
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a ≤ b)
    (h_f_int : IntervalIntegrable f volume a b)
    (h_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x) :
    0 ≤ ∫ x in a..b, f x := by
  have _ := h_f_int
  exact intervalIntegral.integral_nonneg h_order h_nonneg

/--
Certifies that all premises of `integral_nonneg_of_nonneg` are jointly
satisfiable by a non-constant function on a non-degenerate closed interval.
-/
lemma integral_nonneg_of_nonneg_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a ≤ b ∧
      IntervalIntegrable f volume a b ∧
      (∀ x ∈ Set.Icc a b, 0 ≤ f x) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ ≠ f x₂) := by
  refine ⟨id, 0, 1, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact continuous_id.intervalIntegrable 0 1
  · intro x hx
    exact hx.1
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

end Theorem1

section Theorem2

/--
Strict positivity of the interval integral: if `a < b`, `f` is continuous and
non-negative on `[a, b]`, and `f x₀ > 0` for some `x₀ ∈ [a, b]`, then
`∫ x in a..b, f x > 0`.
-/
theorem integral_pos_of_continuous_pos
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Set.Icc a b))
    (h_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (h_pos : ∃ x₀ ∈ Set.Icc a b, 0 < f x₀) :
    0 < ∫ x in a..b, f x := by
  obtain ⟨x₀, hx₀, hfx₀⟩ := h_pos
  -- Milestone 1: Use continuity at `x₀` to find `δ > 0` where `f(x) > f(x₀)/2`.
  have h_eps_pos : 0 < f x₀ / 2 := by linarith
  have h_at : ContinuousWithinAt f (Set.Icc a b) x₀ := h_cont x₀ hx₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp h_at (f x₀ / 2) h_eps_pos
  -- Milestone 2: Construct `[u, v] = [a, b] ∩ [x₀ - δ/2, x₀ + δ/2]`.
  let u : ℝ := max a (x₀ - δ / 2)
  let v : ℝ := min b (x₀ + δ / 2)
  have hau : a ≤ u := le_max_left _ _
  have hvb : v ≤ b := min_le_left _ _
  have huv : u < v := by
    have h1 : a < b := h_order
    have h2 : a < x₀ + δ / 2 := by linarith [hx₀.1]
    have h3 : x₀ - δ / 2 < b := by linarith [hx₀.2]
    have h4 : x₀ - δ / 2 < x₀ + δ / 2 := by linarith
    exact max_lt (lt_min h1 h2) (lt_min h3 h4)
  have h_sub_bound : ∀ x ∈ Set.Icc u v, f x₀ / 2 ≤ f x := by
    intro x hx
    have hx_ab : x ∈ Set.Icc a b := ⟨le_trans hau hx.1, le_trans hx.2 hvb⟩
    have hx_lo : x₀ - δ / 2 ≤ x := le_trans (le_max_right _ _) hx.1
    have hx_hi : x ≤ x₀ + δ / 2 := le_trans hx.2 (min_le_right _ _)
    have hx_dist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h_diff : |f x - f x₀| < f x₀ / 2 := by
      simpa [Real.dist_eq] using hδ hx_ab hx_dist
    have h_low : -(f x₀ / 2) < f x - f x₀ := (abs_lt.mp h_diff).1
    linarith
  -- Milestone 3: Decompose the integral across `a ≤ u ≤ v ≤ b`.
  have h_f_int_ab : IntervalIntegrable f volume a b :=
    h_cont.intervalIntegrable_of_Icc (le_of_lt h_order)
  have h_f_int_au : IntervalIntegrable f volume a u :=
    h_f_int_ab.mono_set (Set.uIcc_subset_uIcc_left (by
      rw [Set.uIcc_of_le (le_of_lt h_order)]
      exact ⟨hau, le_trans (le_of_lt huv) hvb⟩))
  have h_f_int_uv : IntervalIntegrable f volume u v :=
    h_f_int_ab.mono_set (Set.uIcc_subset_uIcc (by
      rw [Set.uIcc_of_le (le_of_lt h_order)]
      exact ⟨hau, le_trans (le_of_lt huv) hvb⟩) (by
      rw [Set.uIcc_of_le (le_of_lt h_order)]
      exact ⟨le_trans hau (le_of_lt huv), hvb⟩))
  have h_f_int_vb : IntervalIntegrable f volume v b :=
    h_f_int_ab.mono_set (Set.uIcc_subset_uIcc_right (by
      rw [Set.uIcc_of_le (le_of_lt h_order)]
      exact ⟨le_trans hau (le_of_lt huv), hvb⟩))
  have h_split :
      ∫ x in a..b, f x =
        (∫ x in a..u, f x) + (∫ x in u..v, f x) + (∫ x in v..b, f x) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals h_f_int_au h_f_int_uv
    have h2 :=
      intervalIntegral.integral_add_adjacent_intervals (h_f_int_au.trans h_f_int_uv) h_f_int_vb
    linarith
  -- Milestone 4: Bound each sub-integral.
  have h_au_nonneg : 0 ≤ ∫ x in a..u, f x :=
    integral_nonneg_of_nonneg f a u hau h_f_int_au
      (fun x hx => h_nonneg x ⟨hx.1, le_trans hx.2 (le_trans (le_of_lt huv) hvb)⟩)
  have h_vb_nonneg : 0 ≤ ∫ x in v..b, f x :=
    integral_nonneg_of_nonneg f v b hvb h_f_int_vb
      (fun x hx => h_nonneg x ⟨le_trans hau (le_trans (le_of_lt huv) hx.1), hx.2⟩)
  have h_uv_ge : (f x₀ / 2) * (v - u) ≤ ∫ x in u..v, f x := by
    have h_const_int : IntervalIntegrable (fun _ : ℝ => f x₀ / 2) volume u v :=
      intervalIntegrable_const
    have h_diff_nonneg : 0 ≤ ∫ x in u..v, (f x - f x₀ / 2) :=
      integral_nonneg_of_nonneg (fun x => f x - f x₀ / 2) u v (le_of_lt huv)
        (h_f_int_uv.sub h_const_int)
        (fun x hx => by linarith [h_sub_bound x hx])
    rw [intervalIntegral.integral_sub h_f_int_uv h_const_int,
      intervalIntegral.integral_const, smul_eq_mul] at h_diff_nonneg
    linarith
  have h_uv_pos : 0 < (f x₀ / 2) * (v - u) := mul_pos h_eps_pos (sub_pos.mpr huv)
  linarith

/--
Certifies that all premises of `integral_pos_of_continuous_pos` are jointly
satisfiable by a non-constant continuous function on `[0, 1]`.
-/
lemma integral_pos_of_continuous_pos_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      (∀ x ∈ Set.Icc a b, 0 ≤ f x) ∧
      (∃ x₀ ∈ Set.Icc a b, 0 < f x₀) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ ≠ f x₂) := by
  refine ⟨id, 0, 1, by norm_num, continuous_id.continuousOn, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hx.1
  · exact ⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

end Theorem2

section Theorem3

/--
Monotonicity of the interval integral: if `a ≤ b` and `f x ≤ g x` on `[a, b]`,
then `∫ x in a..b, f x ≤ ∫ x in a..b, g x`.
-/
theorem integral_mono_of_le
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a ≤ b)
    (h_f_int : IntervalIntegrable f volume a b)
    (h_g_int : IntervalIntegrable g volume a b)
    (h_le : ∀ x ∈ Set.Icc a b, f x ≤ g x) :
    ∫ x in a..b, f x ≤ ∫ x in a..b, g x := by
  have h_diff_nonneg : 0 ≤ ∫ x in a..b, (g x - f x) :=
    integral_nonneg_of_nonneg (fun x => g x - f x) a b h_order
      (h_g_int.sub h_f_int)
      (fun x hx => sub_nonneg.mpr (h_le x hx))
  rw [intervalIntegral.integral_sub h_g_int h_f_int] at h_diff_nonneg
  linarith

/--
Certifies that all premises of `integral_mono_of_le` are jointly satisfiable
by distinct non-constant functions on `[0, 1]`.
-/
lemma integral_mono_of_le_witness :
    ∃ (f g : ℝ → ℝ) (a b : ℝ),
      a ≤ b ∧
      IntervalIntegrable f volume a b ∧
      IntervalIntegrable g volume a b ∧
      (∀ x ∈ Set.Icc a b, f x ≤ g x) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, f x₁ ≠ g x₁) := by
  refine ⟨id, fun x => x + 1, 0, 1, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_id.intervalIntegrable 0 1
  · exact (continuous_id.add continuous_const).intervalIntegrable 0 1
  · intro x _
    change x ≤ x + 1
    linarith
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

end Theorem3

section Theorem4

/--
Comparison bounds for the interval integral: if `a ≤ b` and `m ≤ f x ≤ M` for
all `x ∈ [a, b]`, then `m * (b - a) ≤ ∫ x in a..b, f x ≤ M * (b - a)`.
-/
theorem integral_bounds_of_bounded
    (f : ℝ → ℝ)
    (a b m M : ℝ)
    (h_order : a ≤ b)
    (h_f_int : IntervalIntegrable f volume a b)
    (h_bounds : ∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) :
    m * (b - a) ≤ ∫ x in a..b, f x ∧ ∫ x in a..b, f x ≤ M * (b - a) := by
  have h_m_int : IntervalIntegrable (fun _ : ℝ => m) volume a b := intervalIntegrable_const
  have h_M_int : IntervalIntegrable (fun _ : ℝ => M) volume a b := intervalIntegrable_const
  constructor
  · have h_low : ∫ _ in a..b, m ≤ ∫ x in a..b, f x :=
      integral_mono_of_le (fun _ => m) f a b h_order h_m_int h_f_int
        (fun x hx => (h_bounds x hx).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_low
    linarith
  · have h_high : ∫ x in a..b, f x ≤ ∫ _ in a..b, M :=
      integral_mono_of_le f (fun _ => M) a b h_order h_f_int h_M_int
        (fun x hx => (h_bounds x hx).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h_high
    linarith

/--
Certifies that all premises of `integral_bounds_of_bounded` are jointly
satisfiable by a non-constant bounded function on `[0, 1]`.
-/
lemma integral_bounds_of_bounded_witness :
    ∃ (f : ℝ → ℝ) (a b m M : ℝ),
      a ≤ b ∧
      IntervalIntegrable f volume a b ∧
      (∀ x ∈ Set.Icc a b, m ≤ f x ∧ f x ≤ M) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ ≠ f x₂) := by
  refine ⟨id, 0, 1, 0, 1, by norm_num, continuous_id.intervalIntegrable 0 1, ?_, ?_, ?_⟩
  · intro x hx
    exact hx
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

end Theorem4

section Theorem5

/--
Absolute value integral inequality: if `a ≤ b` and `f` is interval integrable
on `[a, b]`, then `|f|` is interval integrable on `[a, b]` and
`|∫ x in a..b, f x| ≤ ∫ x in a..b, |f x|`.
-/
theorem abs_integral_le_integral_abs
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a ≤ b)
    (h_f_int : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun x => |f x|) volume a b ∧
      |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| := by
  have h_abs_int : IntervalIntegrable (fun x => |f x|) volume a b := by
    simpa [Real.norm_eq_abs] using h_f_int.norm
  have h_neg_le : -∫ x in a..b, |f x| ≤ ∫ x in a..b, f x := by
    have h_step := integral_mono_of_le (fun x => -|f x|) f a b h_order h_abs_int.neg h_f_int
      (fun x _ => neg_abs_le (f x))
    rw [intervalIntegral.integral_neg] at h_step
    exact h_step
  have h_le_pos : ∫ x in a..b, f x ≤ ∫ x in a..b, |f x| :=
    integral_mono_of_le f (fun x => |f x|) a b h_order h_f_int h_abs_int
      (fun x _ => le_abs_self (f x))
  exact ⟨h_abs_int, abs_le.mpr ⟨h_neg_le, h_le_pos⟩⟩

/--
Certifies that all premises of `abs_integral_le_integral_abs` are jointly
satisfiable by a sign-changing continuous function on `[-1, 1]`.
-/
lemma abs_integral_le_integral_abs_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a ≤ b ∧
      IntervalIntegrable f volume a b ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, f x₁ < 0) ∧
      (∃ x₂ ∈ Set.Icc a b, 0 < f x₂) := by
  refine ⟨id, -1, 1, by norm_num, continuous_id.intervalIntegrable (-1) 1, ?_, ?_, ?_⟩
  · exact ⟨0, by norm_num, by norm_num⟩
  · exact ⟨-1, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact ⟨1, ⟨by norm_num, by norm_num⟩, by norm_num⟩

end Theorem5

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integral_nonneg_of_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_nonneg_of_nonneg

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integral_nonneg_of_nonneg_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_nonneg_of_nonneg_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integral_pos_of_continuous_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_pos_of_continuous_pos

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integral_pos_of_continuous_pos_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_pos_of_continuous_pos_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integral_mono_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mono_of_le

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integral_mono_of_le_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_mono_of_le_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integral_bounds_of_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_bounds_of_bounded

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.integral_bounds_of_bounded_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_bounds_of_bounded_witness

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.abs_integral_le_integral_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_integral_le_integral_abs

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.abs_integral_le_integral_abs_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_integral_le_integral_abs_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2
