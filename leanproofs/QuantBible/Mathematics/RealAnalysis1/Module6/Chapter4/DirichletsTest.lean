-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Theorem: Dirichlet's Test for Improper Integrals
# Markdown Proof: [[Proof of Dirichlet's Test for Improper Integrals]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Chapter 6, Theorem 6.30 / Exercise 6.13 (ISBN: 978-0-07-054235-8)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Lean formulation uses `IntervalIntegrable` on `[a, B]` (the Bochner interval integral
  generalizing the Riemann integral) and represents `g ∈ C¹[a, B]` via its derivative `g'`
  with `HasDerivAt g (g' x) x` and `ContinuousOn g' (Set.Icc a B)`. The proof uses the
  integration-by-parts route (Step 4 of the Markdown proof), established without requiring
  continuity of `f` via Fubini's theorem on the triangular domain.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter MeasureTheory Topology

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the uniform bound on the integral of `f` over any subinterval `[B₁, B₂]`
contained in `[a, ∞)` from the uniform bound on the primitive `F(u) = ∫_a^u f`.
-/
private lemma uniform_subinterval_bound
    (f : ℝ → ℝ)
    (a M B₁ B₂ : ℝ)
    (h_int : ∀ B, a ≤ B → IntervalIntegrable f volume a B)
    (h_bound : ∀ u, a ≤ u → |∫ t in a..u, f t| ≤ M)
    (hB₁ : a ≤ B₁)
    (hB₂ : B₁ ≤ B₂) :
    |∫ t in B₁..B₂, f t| ≤ 2 * M := by
  have h_add :
      (∫ t in a..B₁, f t) + (∫ t in B₁..B₂, f t) = ∫ t in a..B₂, f t :=
    intervalIntegral.integral_add_adjacent_intervals
      (h_int B₁ hB₁)
      ((h_int B₂ (hB₁.trans hB₂)).mono_set (Set.uIcc_subset_uIcc_right (by
        rw [Set.uIcc_of_le (hB₁.trans hB₂)]
        exact Set.mem_Icc.mpr ⟨hB₁, hB₂⟩)))
  have h_diff :
      (∫ t in B₁..B₂, f t) = (∫ t in a..B₂, f t) - (∫ t in a..B₁, f t) := by
    linarith
  calc
    |∫ t in B₁..B₂, f t|
      = |(∫ t in a..B₂, f t) - (∫ t in a..B₁, f t)| := by rw [h_diff]
    _ ≤ |∫ t in a..B₂, f t| + |∫ t in a..B₁, f t| := abs_sub _ _
    _ ≤ M + M := add_le_add (h_bound B₂ (hB₁.trans hB₂)) (h_bound B₁ hB₁)
    _ = 2 * M := by ring

/--
Evaluates the integral of `|g'|` over `[B₁, B₂]` when `g` is monotone or antitone on `[a, ∞)`.
-/
private lemma integral_abs_deriv_eq_abs_sub
    (g g' : ℝ → ℝ)
    (a B₁ B₂ : ℝ)
    (h_deriv : ∀ x, a ≤ x → HasDerivAt g (g' x) x)
    (h_cont' : ∀ B, a ≤ B → ContinuousOn g' (Set.Icc a B))
    (h_mono : AntitoneOn g (Set.Ici a) ∨ MonotoneOn g (Set.Ici a))
    (hB₁ : a ≤ B₁)
    (hB₂ : B₁ ≤ B₂) :
    ∫ x in B₁..B₂, |g' x| = |g B₂ - g B₁| := by
  have h_int' : IntervalIntegrable g' volume B₁ B₂ :=
    ((h_cont' B₂ (hB₁.trans hB₂)).mono
      (Set.Icc_subset_Icc hB₁ le_rfl)).intervalIntegrable_of_Icc hB₂
  have h_ftc : ∫ x in B₁..B₂, g' x = g B₂ - g B₁ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => h_deriv x (hB₁.trans (Set.uIcc_of_le hB₂ ▸ hx).1))
      h_int'
  rcases h_mono with h_anti | h_mono
  · have h_nonpos : ∀ x ∈ Set.Icc B₁ B₂, g' x ≤ 0 := by
      intro x hx
      have h_tend := (h_deriv x (hB₁.trans hx.1)).tendsto_slope_zero_right
      refine le_of_tendsto h_tend (eventually_nhdsWithin_of_forall fun t ht => ?_)
      have ht_pos : 0 < t := ht
      have h_le : g (x + t) ≤ g x :=
        h_anti (hB₁.trans hx.1) (Set.mem_Ici.mpr (by linarith [hB₁, hx.1, ht_pos]))
          (le_add_of_nonneg_right ht_pos.le)
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht_pos.le) (sub_nonpos.mpr h_le)
    have h_abs : ∫ x in B₁..B₂, |g' x| = - ∫ x in B₁..B₂, g' x := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hB₂] at hx
      exact abs_of_nonpos (h_nonpos x hx)
    rw [h_abs, h_ftc, abs_of_nonpos (sub_nonpos.mpr (h_anti hB₁ (hB₁.trans hB₂) hB₂))]
  · have h_nonneg : ∀ x ∈ Set.Icc B₁ B₂, 0 ≤ g' x := by
      intro x hx
      have h_tend := (h_deriv x (hB₁.trans hx.1)).tendsto_slope_zero_right
      refine ge_of_tendsto h_tend (eventually_nhdsWithin_of_forall fun t ht => ?_)
      have ht_pos : 0 < t := ht
      have h_le : g x ≤ g (x + t) :=
        h_mono (hB₁.trans hx.1) (Set.mem_Ici.mpr (by linarith [hB₁, hx.1, ht_pos]))
          (le_add_of_nonneg_right ht_pos.le)
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr h_le)
    have h_abs : ∫ x in B₁..B₂, |g' x| = ∫ x in B₁..B₂, g' x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hB₂] at hx
      exact abs_of_nonneg (h_nonneg x hx)
    rw [h_abs, h_ftc, abs_of_nonneg (sub_nonneg.mpr (h_mono hB₁ (hB₁.trans hB₂) hB₂))]

/--
Establishes the integration-by-parts identity for an interval-integrable function `f`
and a continuously differentiable function `g` on `[B₁, B₂]`, proved via Fubini's theorem.
-/
private lemma ibp_subinterval
    (f g g' : ℝ → ℝ)
    (a B₁ B₂ : ℝ)
    (h_int : ∀ B, a ≤ B → IntervalIntegrable f volume a B)
    (h_deriv : ∀ x, a ≤ x → HasDerivAt g (g' x) x)
    (h_cont' : ∀ B, a ≤ B → ContinuousOn g' (Set.Icc a B))
    (hB₁ : a ≤ B₁)
    (hB₂ : B₁ ≤ B₂) :
    ∫ x in B₁..B₂, f x * g x =
      g B₂ * (∫ t in B₁..B₂, f t) - ∫ x in B₁..B₂, g' x * (∫ t in B₁..x, f t) := by
  have h_f_int : IntegrableOn f (Set.Ioc B₁ B₂) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB₂).mp
      ((h_int B₂ (hB₁.trans hB₂)).mono_set (by
        rw [Set.uIcc_of_le hB₂, Set.uIcc_of_le (hB₁.trans hB₂)]
        exact Set.Icc_subset_Icc hB₁ le_rfl))
  have h_g'_int : IntegrableOn g' (Set.Ioc B₁ B₂) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hB₂).mp
      (((h_cont' B₂ (hB₁.trans hB₂)).mono
        (Set.Icc_subset_Icc hB₁ le_rfl)).intervalIntegrable_of_Icc hB₂)
  let μ₁ := volume.restrict (Set.Ioc B₁ B₂)
  let S : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_fst measurable_snd
  have h_prod_int : Integrable (fun p : ℝ × ℝ => f p.1 * g' p.2) (μ₁.prod μ₁) :=
    h_f_int.mul_prod h_g'_int
  have h_ind_int : Integrable (S.indicator fun p : ℝ × ℝ => f p.1 * g' p.2) (μ₁.prod μ₁) :=
    h_prod_int.indicator hS_meas
  have h_swap := MeasureTheory.integral_integral_swap
    (f := fun t x => S.indicator (fun p : ℝ × ℝ => f p.1 * g' p.2) (t, x)) h_ind_int
  have h_lhs :
      ∫ t, ∫ x, S.indicator (fun p : ℝ × ℝ => f p.1 * g' p.2) (t, x) ∂μ₁ ∂μ₁ =
        ∫ t in B₁..B₂, f t * (g B₂ - g t) := by
    rw [intervalIntegral.integral_of_le hB₂]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    dsimp only
    have h_inner :
        ∫ x, S.indicator (fun p : ℝ × ℝ => f p.1 * g' p.2) (t, x) ∂μ₁ =
          f t * ∫ x in t..B₂, g' x := by
      rw [intervalIntegral.integral_of_le ht.2, ← MeasureTheory.integral_const_mul]
      rw [show ∫ x in Set.Ioc t B₂, f t * g' x =
            ∫ x, (Set.Ioc t B₂).indicator (fun x => f t * g' x) x ∂μ₁ by
        rw [MeasureTheory.integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc]
        rw [Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left ht.1.le)]]
      apply MeasureTheory.integral_congr_ae
      have h_ne_t : ∀ᵐ x ∂μ₁, x ≠ t := by
        refine MeasureTheory.ae_restrict_of_ae ?_
        rw [MeasureTheory.ae_iff]
        push Not
        exact MeasureTheory.measure_singleton t
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ne_t] with x hx hxt
      by_cases htx : t ≤ x
      · have h_lt : t < x := lt_of_le_of_ne htx hxt.symm
        simp [S, Set.indicator_of_mem, htx, Set.mem_Ioc, h_lt, hx.2]
      · have h_not : ¬ (t < x) := fun h => htx h.le
        simp [S, Set.indicator_of_notMem, htx, Set.mem_Ioc, h_not]
    rw [h_inner]
    have h_ftc : ∫ x in t..B₂, g' x = g B₂ - g t :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => h_deriv x (hB₁.trans (ht.1.le.trans (Set.uIcc_of_le ht.2 ▸ hx).1)))
        (((h_cont' B₂ (hB₁.trans hB₂)).mono
          (Set.Icc_subset_Icc (hB₁.trans ht.1.le) le_rfl)).intervalIntegrable_of_Icc ht.2)
    rw [h_ftc]
  have h_rhs :
      ∫ x, ∫ t, S.indicator (fun p : ℝ × ℝ => f p.1 * g' p.2) (t, x) ∂μ₁ ∂μ₁ =
        ∫ x in B₁..B₂, g' x * (∫ t in B₁..x, f t) := by
    rw [intervalIntegral.integral_of_le hB₂]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro x hx
    dsimp only
    rw [intervalIntegral.integral_of_le hx.1.le, ← MeasureTheory.integral_const_mul]
    rw [show ∫ t in Set.Ioc B₁ x, g' x * f t =
          ∫ t, (Set.Ioc B₁ x).indicator (fun t => f t * g' x) t ∂μ₁ by
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc]
      rw [Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hx.2)]
      apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
      intro t _
      ring]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    by_cases htx : t ≤ x
    · simp [S, Set.indicator_of_mem, htx, Set.mem_Ioc, ht.1]
    · simp [S, Set.indicator_of_notMem, htx, Set.mem_Ioc, ht.1]
  have h_eq :
      ∫ t in B₁..B₂, f t * (g B₂ - g t) = ∫ x in B₁..B₂, g' x * (∫ t in B₁..x, f t) := by
    rw [← h_lhs, h_swap, h_rhs]
  have h_g_cont : ContinuousOn g (Set.Icc B₁ B₂) := fun x hx =>
    (h_deriv x (hB₁.trans hx.1)).continuousAt.continuousWithinAt
  have h_fg_int : IntervalIntegrable (fun t => f t * g t) volume B₁ B₂ :=
    ((h_int B₂ (hB₁.trans hB₂)).mono_set (by
      rw [Set.uIcc_of_le hB₂, Set.uIcc_of_le (hB₁.trans hB₂)]
      exact Set.Icc_subset_Icc hB₁ le_rfl)).mul_continuousOn
      (by rwa [Set.uIcc_of_le hB₂])
  have h_const_f_int : IntervalIntegrable (fun t => f t * g B₂) volume B₁ B₂ :=
    ((h_int B₂ (hB₁.trans hB₂)).mono_set (by
      rw [Set.uIcc_of_le hB₂, Set.uIcc_of_le (hB₁.trans hB₂)]
      exact Set.Icc_subset_Icc hB₁ le_rfl)).mul_const (g B₂)
  have h_split :
      ∫ t in B₁..B₂, f t * (g B₂ - g t) =
        g B₂ * (∫ t in B₁..B₂, f t) - ∫ t in B₁..B₂, f t * g t := by
    have h_congr :
        ∫ t in B₁..B₂, f t * (g B₂ - g t) =
          ∫ t in B₁..B₂, (f t * g B₂ - f t * g t) := by
      apply intervalIntegral.integral_congr
      intro t _
      ring
    rw [h_congr, intervalIntegral.integral_sub h_const_f_int h_fg_int,
      intervalIntegral.integral_mul_const]
    ring
  linarith

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Dirichlet's test for improper integrals: if `f` is interval integrable on
every `[a, B]` with uniformly bounded primitive `|∫_a^u f| ≤ M`, and `g` is continuously
differentiable on `[a, ∞)`, monotone (non-increasing or non-decreasing), and vanishes at
infinity, then the improper integral `∫_a^∞ f(x) g(x) dx` converges to a finite real limit.
-/
theorem dirichlets_test_improper_integral
    (f g g' : ℝ → ℝ)
    (a M : ℝ)
    (h_M_pos : 0 < M)
    (h_int : ∀ B, a ≤ B → IntervalIntegrable f volume a B)
    (h_bound : ∀ u, a ≤ u → |∫ t in a..u, f t| ≤ M)
    (h_deriv : ∀ x, a ≤ x → HasDerivAt g (g' x) x)
    (h_cont' : ∀ B, a ≤ B → ContinuousOn g' (Set.Icc a B))
    (h_mono : AntitoneOn g (Set.Ici a) ∨ MonotoneOn g (Set.Ici a))
    (h_lim : Tendsto g atTop (nhds 0)) :
    ∃ L : ℝ, Tendsto (fun B => ∫ x in a..B, f x * g x) atTop (nhds L) := by
  -- Milestone 1: Prove the Cauchy criterion for the partial integral `I(B) = ∫_a^B f g`.
  have h_cauchy : Cauchy (Filter.map (fun B => ∫ x in a..B, f x * g x) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, ?_⟩
    intro ε hε
    -- Choose `B₀ ≥ a` such that `|g(x)| < ε / (6M)` for all `x ≥ B₀`.
    have h_pos_thresh : 0 < ε / (6 * M) := div_pos hε (by linarith)
    have h_ev : ∀ᶠ x in atTop, |g x| < ε / (6 * M) := by
      have := (Metric.tendsto_atTop.mp h_lim) (ε / (6 * M)) h_pos_thresh
      rcases this with ⟨N, hN⟩
      exact Filter.eventually_atTop.mpr ⟨N, fun x hx => by
        simpa [Real.dist_eq] using hN x hx⟩
    rcases Filter.eventually_atTop.mp h_ev with ⟨N, hN⟩
    let B₀ := max a N
    have hB₀_a : a ≤ B₀ := le_max_left a N
    refine ⟨(fun B => ∫ x in a..B, f x * g x) '' Set.Ici B₀, ?_, ?_⟩
    · exact Filter.image_mem_map (Filter.mem_atTop B₀)
    · rintro y₁ ⟨B₁, hB₁, rfl⟩ y₂ ⟨B₂, hB₂, rfl⟩
      -- Without loss of generality assume `B₁ ≤ B₂`.
      suffices h_le : ∀ P Q, B₀ ≤ P → P ≤ Q →
          dist (∫ x in a..P, f x * g x) (∫ x in a..Q, f x * g x) < ε by
        rcases le_total B₁ B₂ with h12 | h21
        · exact h_le B₁ B₂ hB₁ h12
        · rw [dist_comm]; exact h_le B₂ B₁ hB₂ h21
      intro P Q hP hPQ
      have hPa : a ≤ P := hB₀_a.trans hP
      have hQa : a ≤ Q := hPa.trans hPQ
      have h_fg_int : ∀ B, a ≤ B → IntervalIntegrable (fun x => f x * g x) volume a B := by
        intro B hB
        exact (h_int B hB).mul_continuousOn (by
          rw [Set.uIcc_of_le hB]
          exact fun x hx => (h_deriv x hx.1).continuousAt.continuousWithinAt)
      have h_diff :
          (∫ x in a..Q, f x * g x) - (∫ x in a..P, f x * g x) =
            ∫ x in P..Q, f x * g x := by
        have h_add := intervalIntegral.integral_add_adjacent_intervals
          (h_fg_int P hPa)
          ((h_fg_int Q hQa).mono_set (by
            rw [Set.uIcc_of_le hPQ, Set.uIcc_of_le hQa]
            exact Set.Icc_subset_Icc hPa le_rfl))
        linarith
      rw [Real.dist_eq, abs_sub_comm, h_diff]
      -- Milestone 2: Apply integration by parts (Step 4, equation 15).
      have h_ibp := ibp_subinterval f g g' a P Q h_int h_deriv h_cont' hPa hPQ
      have h_bound_PQ := uniform_subinterval_bound f a M P Q h_int h_bound hPa hPQ
      have h_deriv_abs := integral_abs_deriv_eq_abs_sub g g' a P Q h_deriv h_cont' h_mono hPa hPQ
      have h_int_g' : IntervalIntegrable (fun x => |g' x|) volume P Q :=
        (((h_cont' Q hQa).mono (Set.Icc_subset_Icc hPa le_rfl)).abs).intervalIntegrable_of_Icc hPQ
      have h_int_prod_bound :
          |∫ x in P..Q, g' x * (∫ t in P..x, f t)| ≤ 2 * M * ∫ x in P..Q, |g' x| := by
        calc
          |∫ x in P..Q, g' x * (∫ t in P..x, f t)|
            ≤ ∫ x in P..Q, |g' x * (∫ t in P..x, f t)| :=
              intervalIntegral.abs_integral_le_integral_abs hPQ
          _ ≤ ∫ x in P..Q, 2 * M * |g' x| := by
              apply intervalIntegral.integral_mono_on hPQ
              · have h_f_cont_prim : ContinuousOn (fun x => ∫ t in P..x, f t) (Set.Icc P Q) := by
                  have h_ion : IntegrableOn f (Set.uIcc P Q) volume := by
                    rw [Set.uIcc_of_le hPQ]
                    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hPQ).mp
                      ((h_int Q hQa).mono_set (by
                        rw [Set.uIcc_of_le hPQ, Set.uIcc_of_le hQa]
                        exact Set.Icc_subset_Icc hPa le_rfl))
                  simpa [Set.uIcc_of_le hPQ] using
                    intervalIntegral.continuousOn_primitive_interval h_ion
                exact ((((h_cont' Q hQa).mono
                  (Set.Icc_subset_Icc hPa le_rfl)).mul
                  h_f_cont_prim).abs).intervalIntegrable_of_Icc hPQ
              · exact h_int_g'.const_mul (2 * M)
              · intro x hx
                rw [abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right
                  (uniform_subinterval_bound f a M P x h_int h_bound hPa hx.1)
                  (abs_nonneg _)
          _ = 2 * M * ∫ x in P..Q, |g' x| :=
              intervalIntegral.integral_const_mul (2 * M) _
      -- Milestone 3: Combine into Step 20 bound `2M (2|g(Q)| + |g(P)|) < ε`.
      have h_step20 :
          |∫ x in P..Q, f x * g x| ≤ 2 * M * (2 * |g Q| + |g P|) := by
        calc
          |∫ x in P..Q, f x * g x|
            = |g Q * (∫ t in P..Q, f t) - ∫ x in P..Q, g' x * (∫ t in P..x, f t)| := by
                rw [h_ibp]
          _ ≤ |g Q * (∫ t in P..Q, f t)| + |∫ x in P..Q, g' x * (∫ t in P..x, f t)| :=
                abs_sub _ _
          _ = |g Q| * |∫ t in P..Q, f t| + |∫ x in P..Q, g' x * (∫ t in P..x, f t)| := by
                rw [abs_mul]
          _ ≤ |g Q| * (2 * M) + 2 * M * ∫ x in P..Q, |g' x| :=
                add_le_add (mul_le_mul_of_nonneg_left h_bound_PQ (abs_nonneg _)) h_int_prod_bound
          _ = 2 * M * |g Q| + 2 * M * |g Q - g P| := by
                rw [h_deriv_abs]; ring
          _ ≤ 2 * M * |g Q| + 2 * M * (|g Q| + |g P|) := by
                gcongr
                exact abs_sub _ _
          _ = 2 * M * (2 * |g Q| + |g P|) := by ring
      have hP_N : N ≤ P := (le_max_right a N).trans hP
      have hQ_N : N ≤ Q := hP_N.trans hPQ
      have hgP : |g P| < ε / (6 * M) := hN P hP_N
      have hgQ : |g Q| < ε / (6 * M) := hN Q hQ_N
      have h_final : 2 * M * (2 * |g Q| + |g P|) < ε := by
        have h_sum : 2 * |g Q| + |g P| < 3 * (ε / (6 * M)) := by linarith
        have h_eq : 2 * M * (3 * (ε / (6 * M))) = ε := by
          field_simp [h_M_pos.ne']
          ring
        calc
          2 * M * (2 * |g Q| + |g P|) < 2 * M * (3 * (ε / (6 * M))) :=
            mul_lt_mul_of_pos_left h_sum (by linarith)
          _ = ε := h_eq
      exact h_step20.trans_lt h_final
  -- Milestone 4: Deduce convergence in the complete space `ℝ`.
  exact cauchy_map_iff_exists_tendsto.mp h_cauchy

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `dirichlets_test_improper_integral` are jointly
satisfiable by the non-constant example `f(t) = 0`, `g(t) = (t + 1)⁻¹` on `[0, ∞)`
with `M = 1`.
-/
lemma dirichlets_test_improper_integral_witness :
    ∃ (f g g' : ℝ → ℝ) (a M : ℝ),
      0 < M ∧
      (∀ B, a ≤ B → IntervalIntegrable f volume a B) ∧
      (∀ u, a ≤ u → |∫ t in a..u, f t| ≤ M) ∧
      (∀ x, a ≤ x → HasDerivAt g (g' x) x) ∧
      (∀ B, a ≤ B → ContinuousOn g' (Set.Icc a B)) ∧
      (AntitoneOn g (Set.Ici a) ∨ MonotoneOn g (Set.Ici a)) ∧
      Tendsto g atTop (nhds 0) ∧
      (∃ t₁ ∈ Set.Ici a, ∃ t₂ ∈ Set.Ici a, g t₁ ≠ g t₂) := by
  refine ⟨fun _ => 0, fun x => (x + 1)⁻¹, fun x => -((x + 1) ^ 2)⁻¹, 0, 1,
    by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B _
    exact intervalIntegrable_const
  · intro u _
    simp
  · intro x hx
    have h_ne : x + 1 ≠ 0 := by linarith
    have h_id : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
    convert h_id.inv h_ne using 1
    field_simp [h_ne]
  · intro B _ x hx
    have h_ne : (x + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hx.1])
    exact (((continuousAt_id.add continuousAt_const).pow 2).inv₀ h_ne).neg.continuousWithinAt
  · left
    intro x hx y hy hxy
    have hx_pos : 0 < x + 1 := by linarith [Set.mem_Ici.mp hx]
    exact inv_anti₀ hx_pos (by linarith)
  · exact tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
  · refine ⟨0, Set.mem_Ici.mpr le_rfl, 1, Set.mem_Ici.mpr (by norm_num), ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.dirichlets_test_improper_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichlets_test_improper_integral

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.dirichlets_test_improper_integral_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirichlets_test_improper_integral_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
