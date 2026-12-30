import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Theorem: Absolute Convergence Implies Convergence for Improper Integrals
# Markdown Proof: [[Proof that Absolute Convergence Implies Convergence for Improper Integrals]]
# Primary Source: W. Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976, Ch. 6
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The function `f : ℝ → ℝ` is represented on `ℝ` and restricted to `[a, ∞)` via the
  integrability hypothesis `∀ B ≥ a, IntervalIntegrable f volume a B`. Integrability
  of `|f|` on `[a, B]` is deduced directly from `IntervalIntegrable.abs`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter MeasureTheory Topology

-- Zone 4: Private Algebraic Helper Lemmas
/--
Relates the integral over `[B₁, B₂]` to the difference of prefix integrals over `[a, B₂]`
and `[a, B₁]` when `f` is interval integrable on `[a, B₁]` and `[a, B₂]`.
-/
private lemma integral_diff_eq_interval
    (a B₁ B₂ : ℝ)
    (g : ℝ → ℝ)
    (h_int₁ : IntervalIntegrable g volume a B₁)
    (h_int₂ : IntervalIntegrable g volume a B₂) :
    (∫ x in a..B₂, g x) - (∫ x in a..B₁, g x) = ∫ x in B₁..B₂, g x := by
  have h_adj : (∫ x in a..B₁, g x) + (∫ x in B₁..B₂, g x) = ∫ x in a..B₂, g x := by
    exact intervalIntegral.integral_add_adjacent_intervals h_int₁ (h_int₁.symm.trans h_int₂)
  linarith

-- Zone 5: Primary Target Theorem
/--
Demonstrates that if `f : ℝ → ℝ` is interval integrable on `[a, B]` for every `B ≥ a`
and the improper integral `∫ x in a..B, |f x|` converges to a finite limit `L_abs` as
`B → ∞`, then the improper integral `∫ x in a..B, f x` converges to a finite limit `L`
satisfying `|L| ≤ L_abs`.
-/
theorem absolute_convergence_implies_convergence
    (a : ℝ)
    (f : ℝ → ℝ)
    (L_abs : ℝ)
    (h_int_f : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (h_abs_conv : Tendsto (fun B => ∫ x in a..B, |f x|) atTop (𝓝 L_abs)) :
    ∃ L : ℝ,
      Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 L) ∧
      |L| ≤ L_abs := by
  -- Step 1: Deduce integrability of `|f|` on every `[a, B]` with `B ≥ a`.
  have h_int_abs : ∀ B ≥ a, IntervalIntegrable (fun x => |f x|) volume a B :=
    fun B hB => (h_int_f B hB).abs
  -- Step 2: Show that `B ↦ ∫ x in a..B, f x` is Cauchy along `atTop`.
  have h_cauchy_abs : CauchySeq (fun B => ∫ x in a..B, |f x|) :=
    h_abs_conv.cauchySeq
  have h_cauchy_f : CauchySeq (fun B => ∫ x in a..B, f x) := by
    rw [Metric.cauchySeq_iff] at h_cauchy_abs ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy_abs ε hε
    refine ⟨max a N, ?_⟩
    intro B₁ hB₁ B₂ hB₂
    have hB₁_a : a ≤ B₁ := le_trans (le_max_left a N) hB₁
    have hB₂_a : a ≤ B₂ := le_trans (le_max_left a N) hB₂
    have hB₁_N : N ≤ B₁ := le_trans (le_max_right a N) hB₁
    have hB₂_N : N ≤ B₂ := le_trans (le_max_right a N) hB₂
    rw [Real.dist_eq]
    have h_diff_f :
        (∫ x in a..B₁, f x) - (∫ x in a..B₂, f x) = ∫ x in B₂..B₁, f x :=
      integral_diff_eq_interval a B₂ B₁ f (h_int_f B₂ hB₂_a) (h_int_f B₁ hB₁_a)
    rw [h_diff_f]
    rcases le_total B₂ B₁ with hle | hge
    · -- Case `B₂ ≤ B₁`: apply the absolute value inequality for proper integrals.
      have h_tri : |∫ x in B₂..B₁, f x| ≤ ∫ x in B₂..B₁, |f x| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hle
      have h_diff_abs :
          (∫ x in a..B₁, |f x|) - (∫ x in a..B₂, |f x|) = ∫ x in B₂..B₁, |f x| :=
        integral_diff_eq_interval a B₂ B₁ (fun x => |f x|)
          (h_int_abs B₂ hB₂_a) (h_int_abs B₁ hB₁_a)
      have h_abs_lt : dist (∫ x in a..B₁, |f x|) (∫ x in a..B₂, |f x|) < ε :=
        hN B₁ hB₁_N B₂ hB₂_N
      rw [Real.dist_eq, h_diff_abs] at h_abs_lt
      have h_nonneg : 0 ≤ ∫ x in B₂..B₁, |f x| :=
        intervalIntegral.integral_nonneg hle (fun x _ => abs_nonneg (f x))
      calc
        |∫ x in B₂..B₁, f x| ≤ ∫ x in B₂..B₁, |f x| := h_tri
        _ = |(∫ x in B₂..B₁, |f x|)| := (abs_of_nonneg h_nonneg).symm
        _ < ε := h_abs_lt
    · -- Case `B₁ ≤ B₂`: invert the orientation of integration.
      have h_symm : ∫ x in B₂..B₁, f x = -(∫ x in B₁..B₂, f x) :=
        intervalIntegral.integral_symm B₁ B₂
      rw [h_symm, abs_neg]
      have h_tri : |∫ x in B₁..B₂, f x| ≤ ∫ x in B₁..B₂, |f x| := by
        simpa [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hge
      have h_diff_abs :
          (∫ x in a..B₂, |f x|) - (∫ x in a..B₁, |f x|) = ∫ x in B₁..B₂, |f x| :=
        integral_diff_eq_interval a B₁ B₂ (fun x => |f x|)
          (h_int_abs B₁ hB₁_a) (h_int_abs B₂ hB₂_a)
      have h_abs_lt : dist (∫ x in a..B₂, |f x|) (∫ x in a..B₁, |f x|) < ε :=
        hN B₂ hB₂_N B₁ hB₁_N
      rw [Real.dist_eq, h_diff_abs] at h_abs_lt
      have h_nonneg : 0 ≤ ∫ x in B₁..B₂, |f x| :=
        intervalIntegral.integral_nonneg hge (fun x _ => abs_nonneg (f x))
      calc
        |∫ x in B₁..B₂, f x| ≤ ∫ x in B₁..B₂, |f x| := h_tri
        _ = |(∫ x in B₁..B₂, |f x|)| := (abs_of_nonneg h_nonneg).symm
        _ < ε := h_abs_lt
  -- Obtain the finite limit `L` using completeness of `ℝ`.
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete h_cauchy_f
  -- Step 4: Pass to the limit in the finite-interval absolute value inequality.
  have h_abs_lim : Tendsto (fun B => |∫ x in a..B, f x|) atTop (𝓝 |L|) :=
    hL.abs
  have h_ev_le : ∀ᶠ B in atTop, |∫ x in a..B, f x| ≤ ∫ x in a..B, |f x| := by
    filter_upwards [eventually_ge_atTop a] with B hB
    simpa [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) hB
  have h_le : |L| ≤ L_abs := le_of_tendsto_of_tendsto h_abs_lim h_abs_conv h_ev_le
  exact ⟨L, hL, h_le⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `absolute_convergence_implies_convergence` are jointly
satisfiable by the non-constant exponentially decaying function `x ↦ exp (-x)` on `[0, ∞)`.
-/
lemma absolute_convergence_implies_convergence_witness :
    ∃ (a : ℝ) (f : ℝ → ℝ) (L_abs : ℝ),
      (∀ B ≥ a, IntervalIntegrable f volume a B) ∧
      Tendsto (fun B => ∫ x in a..B, |f x|) atTop (𝓝 L_abs) ∧
      (Set.Ici a).Nonempty ∧
      (∃ x₁ ∈ Set.Ici a, ∃ x₂ ∈ Set.Ici a, f x₁ ≠ f x₂) := by
  refine ⟨0, fun x => Real.exp (-x), 1, ?_, ?_, ?_, ?_⟩
  · intro B _
    exact (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 B
  · have h_eq : (fun B => ∫ x in (0 : ℝ)..B, |Real.exp (-x)|) =
        fun B => 1 - Real.exp (-B) := by
      ext B
      have h_abs : (fun x => |Real.exp (-x)|) = fun x => Real.exp (-x) := by
        ext x
        exact abs_of_pos (Real.exp_pos (-x))
      rw [h_abs]
      have h_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) B,
          HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-x)) x := by
        intro x _
        have h := ((hasDerivAt_id x).neg.exp).neg
        convert h using 1
        · funext t; rfl
        · simp
      have h_int : IntervalIntegrable (fun x => Real.exp (-x)) volume 0 B :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 B
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int]
      simp [sub_eq_add_neg, add_comm]
    rw [h_eq]
    have h_exp_zero : Tendsto (fun B : ℝ => Real.exp (-B)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    simpa using tendsto_const_nhds.sub h_exp_zero
  · exact ⟨0, by simp⟩
  · refine ⟨0, by simp, 1, by norm_num, ?_⟩
    simp only [neg_zero, Real.exp_zero]
    exact ne_of_gt (Real.exp_lt_one_iff.mpr (by norm_num))

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.absolute_convergence_implies_convergence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absolute_convergence_implies_convergence

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.absolute_convergence_implies_convergence_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms absolute_convergence_implies_convergence_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
