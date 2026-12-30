-- Zone 1: Targeted Imports
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 2
# Target: Theorem: Cauchy-Bunyakovsky-Schwarz Inequality for Integrals
# Markdown Proof: [[Proof of the Cauchy-Bunyakovsky-Schwarz Inequality for Integrals]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976
  (ISBN: 978-0070542358)
# Signature Fidelity Note: Part 1 mirrors the Markdown statement using Mathlib's
  `IntervalIntegrable f MeasureTheory.volume a b`. Because Bochner `L¹` integrability
  is not closed under multiplication in general, the integrability of `f^2`, `g^2`,
  and `f * g` are exposed as explicit atomic hypotheses (`h_f2_int`, `h_g2_int`,
  `h_fg_int`). Part 2 mirrors the equality characterization for `ContinuousOn` functions
  on `Set.Icc a b`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

open MeasureTheory Set

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expands the integral of `(λ * f x + g x) ^ 2` into a quadratic polynomial in `λ`.
-/
private lemma quadratic_integral_expand
    (f g : ℝ → ℝ)
    (a b lam : ℝ)
    (h_f2_int : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (h_g2_int : IntervalIntegrable (fun x => g x ^ 2) volume a b)
    (h_fg_int : IntervalIntegrable (fun x => f x * g x) volume a b) :
    ∫ x in a..b, (lam * f x + g x) ^ 2 =
      lam ^ 2 * (∫ x in a..b, f x ^ 2) +
        2 * lam * (∫ x in a..b, f x * g x) +
        (∫ x in a..b, g x ^ 2) := by
  have h_eq : (fun x => (lam * f x + g x) ^ 2) =
      fun x => (lam ^ 2 * f x ^ 2 + (2 * lam) * (f x * g x)) + g x ^ 2 := by
    ext x
    ring
  rw [h_eq]
  rw [intervalIntegral.integral_add
    ((h_f2_int.const_mul (lam ^ 2)).add (h_fg_int.const_mul (2 * lam))) h_g2_int]
  rw [intervalIntegral.integral_add
    (h_f2_int.const_mul (lam ^ 2)) (h_fg_int.const_mul (2 * lam))]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/--
Establishes that a non-negative continuous function on `[a, b]` with zero interval
integral vanishes identically on `[a, b]`.
-/
private lemma eq_zero_on_Icc_of_integral_eq_zero
    (u : ℝ → ℝ)
    (a b : ℝ)
    (h_lt : a < b)
    (h_cont : ContinuousOn u (Set.Icc a b))
    (h_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ u x)
    (h_zero : ∫ x in a..b, u x = 0) :
    ∀ x ∈ Set.Icc a b, u x = 0 := by
  intro x₀ hx₀
  by_contra h_ne
  have h_pos : 0 < u x₀ := lt_of_le_of_ne (h_nonneg x₀ hx₀) (Ne.symm h_ne)
  have h_at : ContinuousWithinAt u (Set.Icc a b) x₀ := h_cont x₀ hx₀
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp h_at (u x₀ / 2) (by linarith)
  let c := max a (x₀ - δ / 2)
  let d := min b (x₀ + δ / 2)
  have h_cd_lt : c < d := by
    simp only [c, d, max_lt_iff, lt_min_iff]
    exact ⟨⟨h_lt, by linarith [hx₀.2]⟩, ⟨by linarith [hx₀.1], by linarith⟩⟩
  have h_ca : a ≤ c := le_max_left _ _
  have h_db : d ≤ b := min_le_left _ _
  have h_sub : ∀ x ∈ Set.Icc c d, u x₀ / 2 ≤ u x := by
    intro x hx
    have hx_Icc : x ∈ Set.Icc a b := ⟨le_trans h_ca hx.1, le_trans hx.2 h_db⟩
    have hx_dist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x₀ - δ / 2 ≤ c := le_max_right _ _
      have h2 : d ≤ x₀ + δ / 2 := min_le_right _ _
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h_dist_u : dist (u x) (u x₀) < u x₀ / 2 := hδ hx_Icc hx_dist
    rw [Real.dist_eq, abs_lt] at h_dist_u
    linarith
  have h_u_int : IntervalIntegrable u volume a b :=
    h_cont.intervalIntegrable_of_Icc (le_of_lt h_lt)
  have h_int_pos : 0 < ∫ x in a..b, u x := by
    have h_ac : 0 ≤ ∫ x in a..c, u x :=
      intervalIntegral.integral_nonneg h_ca fun x hx =>
        h_nonneg x ⟨hx.1, le_trans hx.2 (le_trans (le_of_lt h_cd_lt) h_db)⟩
    have h_db_int : 0 ≤ ∫ x in d..b, u x :=
      intervalIntegral.integral_nonneg h_db fun x hx =>
        h_nonneg x ⟨le_trans (le_trans h_ca (le_of_lt h_cd_lt)) hx.1, hx.2⟩
    have h_cd_pos : 0 < ∫ x in c..d, u x := by
      have h_le_cd : (u x₀ / 2) * (d - c) ≤ ∫ x in c..d, u x := by
        have h_const : ∫ _x in c..d, (u x₀ / 2) = (u x₀ / 2) * (d - c) := by
          simp [intervalIntegral.integral_const]; ring
        rw [← h_const]
        exact intervalIntegral.integral_mono_on (le_of_lt h_cd_lt)
          intervalIntegrable_const
          (h_u_int.mono_set (Set.uIcc_subset_uIcc_left
            (by rw [Set.uIcc_of_le (le_of_lt h_lt)]; exact ⟨h_ca, le_trans (le_of_lt h_cd_lt) h_db⟩)
            |> fun _ => by
              rw [Set.uIcc_of_le (le_of_lt h_cd_lt), Set.uIcc_of_le (le_of_lt h_lt)]
              exact Set.Icc_subset_Icc h_ca h_db))
          h_sub
      have h_prod_pos : 0 < (u x₀ / 2) * (d - c) := mul_pos (by linarith) (sub_pos.mpr h_cd_lt)
      linarith
    have h_split1 : (∫ x in a..c, u x) + (∫ x in c..d, u x) = ∫ x in a..d, u x :=
      intervalIntegral.integral_add_adjacent_intervals
        (h_u_int.mono_set (by
          rw [Set.uIcc_of_le h_ca, Set.uIcc_of_le (le_of_lt h_lt)]
          exact Set.Icc_subset_Icc le_rfl (le_trans (le_of_lt h_cd_lt) h_db)))
        (h_u_int.mono_set (by
          rw [Set.uIcc_of_le (le_of_lt h_cd_lt), Set.uIcc_of_le (le_of_lt h_lt)]
          exact Set.Icc_subset_Icc h_ca h_db))
    have h_split2 : (∫ x in a..d, u x) + (∫ x in d..b, u x) = ∫ x in a..b, u x :=
      intervalIntegral.integral_add_adjacent_intervals
        (h_u_int.mono_set (by
          rw [Set.uIcc_of_le (le_trans h_ca (le_of_lt h_cd_lt)), Set.uIcc_of_le (le_of_lt h_lt)]
          exact Set.Icc_subset_Icc le_rfl h_db))
        (h_u_int.mono_set (by
          rw [Set.uIcc_of_le h_db, Set.uIcc_of_le (le_of_lt h_lt)]
          exact Set.Icc_subset_Icc (le_trans h_ca (le_of_lt h_cd_lt)) le_rfl))
    linarith
  linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Cauchy-Bunyakovsky-Schwarz inequality for interval-integrable
real-valued functions over `[a, b]` with `a ≤ b`.
-/
theorem cauchy_schwarz_integral
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_le : a ≤ b)
    (h_f2_int : IntervalIntegrable (fun x => f x ^ 2) volume a b)
    (h_g2_int : IntervalIntegrable (fun x => g x ^ 2) volume a b)
    (h_fg_int : IntervalIntegrable (fun x => f x * g x) volume a b) :
    (∫ x in a..b, f x * g x) ^ 2 ≤ (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) := by
  let A := ∫ x in a..b, f x ^ 2
  let B := ∫ x in a..b, f x * g x
  let C := ∫ x in a..b, g x ^ 2
  -- Milestone 1: Non-negativity of the quadratic polynomial `Q(λ) = Aλ² + 2Bλ + C`.
  have h_quad : ∀ lam : ℝ, 0 ≤ lam ^ 2 * A + 2 * lam * B + C := by
    intro lam
    have h_nn : 0 ≤ ∫ x in a..b, (lam * f x + g x) ^ 2 :=
      intervalIntegral.integral_nonneg h_le fun x _ => sq_nonneg (lam * f x + g x)
    rwa [quadratic_integral_expand f g a b lam h_f2_int h_g2_int h_fg_int] at h_nn
  -- Milestone 2: Non-negativity of `A`.
  have h_A_nn : 0 ≤ A :=
    intervalIntegral.integral_nonneg h_le fun x _ => sq_nonneg (f x)
  -- Milestone 3: Case split on `A = 0` versus `A > 0`.
  by_cases h_A_zero : A = 0
  · have h_B_zero : B = 0 := by
      by_contra h_B_ne
      have h_2B_ne : 2 * B ≠ 0 := mul_ne_zero (by norm_num) h_B_ne
      let lam0 := -(C + 1) / (2 * B)
      have h_val := h_quad lam0
      rw [h_A_zero] at h_val
      have h_simp : lam0 ^ 2 * 0 + 2 * lam0 * B + C = -1 := by
        dsimp [lam0]
        field_simp [h_B_ne]
        ring
      linarith
    simp [A, B, h_A_zero, h_B_zero]
  · have h_A_pos : 0 < A := lt_of_le_of_ne h_A_nn (Ne.symm h_A_zero)
    let lamStar := -B / A
    have h_val := h_quad lamStar
    have h_simp : lamStar ^ 2 * A + 2 * lamStar * B + C = C - B ^ 2 / A := by
      dsimp [lamStar]
      field_simp [h_A_zero]
      ring
    rw [h_simp] at h_val
    have h_mul : 0 ≤ A * (C - B ^ 2 / A) := mul_nonneg h_A_nn h_val
    have h_ac : A * (C - B ^ 2 / A) = A * C - B ^ 2 := by
      field_simp [h_A_zero]
    rw [h_ac] at h_mul
    linarith

/--
Characterizes the equality case of the Cauchy-Bunyakovsky-Schwarz inequality
for continuous functions on `[a, b]` with `a ≤ b` as linear dependence on `[a, b]`.
-/
theorem cauchy_schwarz_integral_eq_iff
    (f g : ℝ → ℝ)
    (a b : ℝ)
    (h_le : a ≤ b)
    (h_f_cont : ContinuousOn f (Set.Icc a b))
    (h_g_cont : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, f x * g x) ^ 2 = (∫ x in a..b, f x ^ 2) * (∫ x in a..b, g x ^ 2) ↔
      ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ ∀ x ∈ Set.Icc a b, α * f x + β * g x = 0 := by
  let A := ∫ x in a..b, f x ^ 2
  let B := ∫ x in a..b, f x * g x
  let C := ∫ x in a..b, g x ^ 2
  have h_f2_int : IntervalIntegrable (fun x => f x ^ 2) volume a b :=
    (h_f_cont.pow 2).intervalIntegrable_of_Icc h_le
  have h_g2_int : IntervalIntegrable (fun x => g x ^ 2) volume a b :=
    (h_g_cont.pow 2).intervalIntegrable_of_Icc h_le
  have h_fg_int : IntervalIntegrable (fun x => f x * g x) volume a b :=
    (h_f_cont.mul h_g_cont).intervalIntegrable_of_Icc h_le
  constructor
  · intro h_eq
    by_cases h_ab : a = b
    · subst h_ab
      by_cases h_fa : f a = 0
      · exact ⟨1, 0, Or.inl (by norm_num), fun x hx => by
          have : x = a := le_antisymm hx.2 hx.1
          simp [this, h_fa]⟩
      · exact ⟨g a, -f a, Or.inr (neg_ne_zero.mpr h_fa), fun x hx => by
          have : x = a := le_antisymm hx.2 hx.1
          rw [this]; ring⟩
    · have h_lt : a < b := lt_of_le_of_ne h_le h_ab
      have h_A_nn : 0 ≤ A :=
        intervalIntegral.integral_nonneg h_le fun x _ => sq_nonneg (f x)
      by_cases h_A_zero : A = 0
      · have h_f_zero : ∀ x ∈ Set.Icc a b, f x = 0 := by
          have h_sq_zero := eq_zero_on_Icc_of_integral_eq_zero (fun x => f x ^ 2) a b h_lt
            (h_f_cont.pow 2) (fun x _ => sq_nonneg (f x)) h_A_zero
          intro x hx
          exact sq_eq_zero_iff.mp (h_sq_zero x hx)
        exact ⟨1, 0, Or.inl (by norm_num), fun x hx => by simp [h_f_zero x hx]⟩
      · have h_A_pos : 0 < A := lt_of_le_of_ne h_A_nn (Ne.symm h_A_zero)
        let lamStar := -B / A
        have h_Q_zero : ∫ x in a..b, (lamStar * f x + g x) ^ 2 = 0 := by
          rw [quadratic_integral_expand f g a b lamStar h_f2_int h_g2_int h_fg_int]
          change lamStar ^ 2 * A + 2 * lamStar * B + C = 0
          have h_eq' : B ^ 2 = A * C := h_eq
          dsimp [lamStar]
          field_simp [h_A_zero]
          linarith
        have h_u_cont : ContinuousOn (fun x => (lamStar * f x + g x) ^ 2) (Set.Icc a b) :=
          ((continuousOn_const.mul h_f_cont).add h_g_cont).pow 2
        have h_u_zero := eq_zero_on_Icc_of_integral_eq_zero
          (fun x => (lamStar * f x + g x) ^ 2) a b h_lt
          h_u_cont (fun x _ => sq_nonneg _) h_Q_zero
        refine ⟨lamStar, 1, Or.inr (by norm_num), fun x hx => ?_⟩
        have h_sq : (lamStar * f x + g x) ^ 2 = 0 := h_u_zero x hx
        have h_lin : lamStar * f x + g x = 0 := sq_eq_zero_iff.mp h_sq
        linarith
  · rintro ⟨α, β, h_ne, h_dep⟩
    by_cases h_α : α = 0
    · have h_β : β ≠ 0 := h_ne.resolve_left (not_not.mpr h_α)
      have h_g_zero : ∀ x ∈ Set.Icc a b, g x = 0 := by
        intro x hx
        have hx_dep := h_dep x hx
        rw [h_α, zero_mul, zero_add] at hx_dep
        exact (mul_eq_zero.mp hx_dep).resolve_left h_β
      have h_B_zero : ∫ x in a..b, f x * g x = 0 := by
        have h_eq : Set.EqOn (fun x => f x * g x) (fun _ => 0) (Set.uIcc a b) := by
          intro x hx
          rw [Set.uIcc_of_le h_le] at hx
          simp [h_g_zero x hx]
        rw [intervalIntegral.integral_congr h_eq, intervalIntegral.integral_zero]
      have h_C_zero : ∫ x in a..b, g x ^ 2 = 0 := by
        have h_eq : Set.EqOn (fun x => g x ^ 2) (fun _ => 0) (Set.uIcc a b) := by
          intro x hx
          rw [Set.uIcc_of_le h_le] at hx
          simp [h_g_zero x hx]
        rw [intervalIntegral.integral_congr h_eq, intervalIntegral.integral_zero]
      simp [h_B_zero, h_C_zero]
    · let k := -β / α
      have h_f_eq : ∀ x ∈ Set.Icc a b, f x = k * g x := by
        intro x hx
        have hx_dep := h_dep x hx
        dsimp [k]
        field_simp [h_α]
        linarith
      have h_B_eq : ∫ x in a..b, f x * g x = k * ∫ x in a..b, g x ^ 2 := by
        have h_eq : Set.EqOn (fun x => f x * g x) (fun x => k * g x ^ 2) (Set.uIcc a b) := by
          intro x hx
          rw [Set.uIcc_of_le h_le] at hx
          dsimp only
          rw [h_f_eq x hx]; ring
        rw [intervalIntegral.integral_congr h_eq, intervalIntegral.integral_const_mul]
      have h_A_eq : ∫ x in a..b, f x ^ 2 = k ^ 2 * ∫ x in a..b, g x ^ 2 := by
        have h_eq : Set.EqOn (fun x => f x ^ 2) (fun x => k ^ 2 * g x ^ 2) (Set.uIcc a b) := by
          intro x hx
          rw [Set.uIcc_of_le h_le] at hx
          dsimp only
          rw [h_f_eq x hx]; ring
        rw [intervalIntegral.integral_congr h_eq, intervalIntegral.integral_const_mul]
      rw [h_B_eq, h_A_eq]
      ring

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `cauchy_schwarz_integral` and
`cauchy_schwarz_integral_eq_iff` are jointly satisfiable by non-constant
continuous functions over a non-degenerate closed interval.
-/
lemma cauchy_schwarz_integral_witness :
    ∃ (f g : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      ContinuousOn g (Set.Icc a b) ∧
      IntervalIntegrable (fun x => f x ^ 2) volume a b ∧
      IntervalIntegrable (fun x => g x ^ 2) volume a b ∧
      IntervalIntegrable (fun x => f x * g x) volume a b ∧
      (Set.Icc a b).Nonempty ∧
      (∃ x₁ ∈ Set.Icc a b, ∃ x₂ ∈ Set.Icc a b, f x₁ ≠ f x₂) := by
  refine ⟨id, fun x => x ^ 2, 0, 1, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_id.continuousOn
  · exact (continuous_pow 2).continuousOn
  · exact (continuous_id.pow 2).intervalIntegrable 0 1
  · exact ((continuous_pow 2).pow 2).intervalIntegrable 0 1
  · exact (continuous_id.mul (continuous_pow 2)).intervalIntegrable 0 1
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.cauchy_schwarz_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_integral

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.cauchy_schwarz_integral_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_integral_eq_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.cauchy_schwarz_integral_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_schwarz_integral_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2
