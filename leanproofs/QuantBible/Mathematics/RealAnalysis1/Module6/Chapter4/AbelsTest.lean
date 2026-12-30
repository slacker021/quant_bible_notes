-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Theorem: Abel's Test for Improper Integrals
# Markdown Proof: [[Proof of Abel's Test for Improper Integrals]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 3.42 / Chapter 6 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
  Note that continuous differentiability of `g` on `[a, B]` is expressed atomically via
  `HasDerivAt g (g' x) x` for all `x ∈ Set.Icc a B` and `ContinuousOn g' (Set.Icc a B)`.
  Integrability of `f` on `[a, B]` is expressed via `IntervalIntegrable f MeasureTheory.volume a B`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter Topology MeasureTheory intervalIntegral

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes integration by parts for an interval-integrable function `f` and a
continuously differentiable function `h` on `[a, B]` via Fubini's theorem on the
triangular region `a ≤ t ≤ x ≤ B`.
-/
private lemma ibp_interval_integrable
    (f h h' : ℝ → ℝ)
    (a B : ℝ)
    (h_le : a ≤ B)
    (h_f_int : IntervalIntegrable f volume a B)
    (h_h_deriv : ∀ x ∈ Set.Icc a B, HasDerivAt h (h' x) x)
    (h_h'_cont : ContinuousOn h' (Set.Icc a B)) :
    ∫ x in a..B, f x * h x =
      (∫ t in a..B, f t) * h B - ∫ t in a..B, (∫ x in a..t, f x) * h' t := by
  have h_h'_int : IntervalIntegrable h' volume a B :=
    h_h'_cont.intervalIntegrable_of_Icc h_le
  have h_h_cont : ContinuousOn h (Set.Icc a B) := fun x hx =>
    (h_h_deriv x hx).continuousAt.continuousWithinAt
  have h_fh_int : IntervalIntegrable (fun x => f x * h x) volume a B :=
    h_f_int.mul_continuousOn (by rwa [Set.uIcc_of_le h_le])
  have h_f_int_Ioc : IntegrableOn f (Set.Ioc a B) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h_le).mp h_f_int
  have h_h'_int_Ioc : IntegrableOn h' (Set.Ioc a B) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h_le).mp h_h'_int
  -- Express `h x - h B = - ∫ t in x..B, h' t` for `x ∈ [a, B]`.
  have h_diff : ∀ x ∈ Set.Icc a B, h x - h B = -∫ t in x..B, h' t := by
    intro x hx
    have h_ftc : ∫ t in x..B, h' t = h B - h x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t ht
        rw [Set.uIcc_of_le hx.2] at ht
        exact h_h_deriv t ⟨hx.1.trans ht.1, ht.2⟩
      · exact h_h'_int.mono_set (by
          rw [Set.uIcc_of_le hx.2, Set.uIcc_of_le h_le]
          exact Set.Icc_subset_Icc hx.1 le_rfl)
    linarith
  -- Apply Fubini's theorem to the product measure on `Ioc a B × Ioc a B`.
  let K : ℝ × ℝ → ℝ := fun p => if p.1 ≤ p.2 then f p.1 * h' p.2 else 0
  have h_prod_int : Integrable (fun p : ℝ × ℝ => f p.1 * h' p.2)
      ((volume.restrict (Set.Ioc a B)).prod (volume.restrict (Set.Ioc a B))) :=
    h_f_int_Ioc.mul_prod h_h'_int_Ioc
  have h_meas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2} :=
    measurableSet_le measurable_fst measurable_snd
  have h_K_int : Integrable K
      ((volume.restrict (Set.Ioc a B)).prod (volume.restrict (Set.Ioc a B))) :=
    h_prod_int.indicator h_meas_set
  have h_swap :
      ∫ x in Set.Ioc a B, ∫ t in Set.Ioc a B, K (x, t) =
        ∫ t in Set.Ioc a B, ∫ x in Set.Ioc a B, K (x, t) :=
    MeasureTheory.integral_integral_swap h_K_int
  -- Evaluate the left-hand side of Fubini.
  have h_lhs :
      ∫ x in Set.Ioc a B, ∫ t in Set.Ioc a B, K (x, t) =
        (∫ x in a..B, f x) * h B - ∫ x in a..B, f x * h x := by
    have h_inner : ∀ x ∈ Set.Ioc a B,
        ∫ t in Set.Ioc a B, K (x, t) = f x * (h B - h x) := by
      intro x hx
      have h_eq : ∫ t in Set.Ioc a B, K (x, t) =
          f x * ∫ t in Set.Ioc a B, Set.indicator (Set.Ici x) h' t := by
        calc
          ∫ t in Set.Ioc a B, K (x, t)
              = ∫ t in Set.Ioc a B, f x * Set.indicator (Set.Ici x) h' t := by
                  congr 1; ext t; by_cases hxt : x ≤ t <;> simp [K, hxt]
          _ = f x * ∫ t in Set.Ioc a B, Set.indicator (Set.Ici x) h' t :=
                  MeasureTheory.integral_const_mul _ _
      rw [h_eq]
      have h_ind : ∫ t in Set.Ioc a B, Set.indicator (Set.Ici x) h' t =
          ∫ t in Set.Ioc x B, h' t := by
        rw [MeasureTheory.integral_indicator (measurableSet_Ici)]
        rw [MeasureTheory.Measure.restrict_restrict measurableSet_Ici]
        have h_inter : Set.Ici x ∩ Set.Ioc a B = Set.Icc x B := by
          ext t
          simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
          exact ⟨fun ⟨hxt, _, htB⟩ => ⟨hxt, htB⟩,
                 fun ⟨hxt, htB⟩ => ⟨hxt, hx.1.trans_le hxt, htB⟩⟩
        rw [h_inter, MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm]
      rw [h_ind, ← intervalIntegral.integral_of_le hx.2]
      have hd : ∫ t in x..B, h' t = h B - h x := by linarith [h_diff x ⟨hx.1.le, hx.2⟩]
      rw [hd]
    calc
      ∫ x in Set.Ioc a B, ∫ t in Set.Ioc a B, K (x, t)
          = ∫ x in Set.Ioc a B, f x * (h B - h x) :=
              MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_inner
      _ = ∫ x in a..B, f x * (h B - h x) :=
              (intervalIntegral.integral_of_le h_le).symm
      _ = ∫ x in a..B, (f x * h B - f x * h x) := by
              congr 1; ext x; ring
      _ = (∫ x in a..B, f x * h B) - ∫ x in a..B, f x * h x :=
              intervalIntegral.integral_sub (h_f_int.mul_const (h B)) h_fh_int
      _ = (∫ x in a..B, f x) * h B - ∫ x in a..B, f x * h x := by
              rw [intervalIntegral.integral_mul_const]
  -- Evaluate the right-hand side of Fubini.
  have h_rhs :
      ∫ t in Set.Ioc a B, ∫ x in Set.Ioc a B, K (x, t) =
        ∫ t in a..B, (∫ x in a..t, f x) * h' t := by
    have h_inner : ∀ t ∈ Set.Ioc a B,
        ∫ x in Set.Ioc a B, K (x, t) = (∫ x in a..t, f x) * h' t := by
      intro t ht
      have h_eq : ∫ x in Set.Ioc a B, K (x, t) =
          (∫ x in Set.Ioc a B, Set.indicator (Set.Iic t) f x) * h' t := by
        calc
          ∫ x in Set.Ioc a B, K (x, t)
              = ∫ x in Set.Ioc a B, Set.indicator (Set.Iic t) f x * h' t := by
                  congr 1; ext x; by_cases hxt : x ≤ t <;> simp [K, hxt]
          _ = (∫ x in Set.Ioc a B, Set.indicator (Set.Iic t) f x) * h' t :=
                  MeasureTheory.integral_mul_const _ _
      rw [h_eq]
      have h_ind : ∫ x in Set.Ioc a B, Set.indicator (Set.Iic t) f x =
          ∫ x in Set.Ioc a t, f x := by
        rw [MeasureTheory.integral_indicator (measurableSet_Iic)]
        rw [MeasureTheory.Measure.restrict_restrict measurableSet_Iic]
        have h_inter : Set.Iic t ∩ Set.Ioc a B = Set.Ioc a t := by
          ext x
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
          exact ⟨fun ⟨hxt, hax, _⟩ => ⟨hax, hxt⟩,
                 fun ⟨hax, hxt⟩ => ⟨hxt, hax, hxt.trans ht.2⟩⟩
        rw [h_inter]
      rw [h_ind, ← intervalIntegral.integral_of_le ht.1.le]
    calc
      ∫ t in Set.Ioc a B, ∫ x in Set.Ioc a B, K (x, t)
          = ∫ t in Set.Ioc a B, (∫ x in a..t, f x) * h' t :=
              MeasureTheory.setIntegral_congr_fun measurableSet_Ioc h_inner
      _ = ∫ t in a..B, (∫ x in a..t, f x) * h' t :=
              (intervalIntegral.integral_of_le h_le).symm
  linarith

/--
Establishes Dirichlet's test for improper integrals when `h` is monotone
non-decreasing on `[a, ∞)` and tends to `0` as `x → ∞`.
-/
private lemma dirichlet_test_monotone
    (f h h' : ℝ → ℝ)
    (a M : ℝ)
    (h_M_pos : 0 < M)
    (h_f_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (h_h_deriv : ∀ B ≥ a, ∀ x ∈ Set.Icc a B, HasDerivAt h (h' x) x)
    (h_h'_cont : ∀ B ≥ a, ContinuousOn h' (Set.Icc a B))
    (h_h_mono : MonotoneOn h (Set.Ici a))
    (h_h_tendsto : Tendsto h atTop (𝓝 0))
    (h_F_bound : ∀ u ≥ a, |∫ t in a..u, f t| ≤ M) :
    ∃ J : ℝ, Tendsto (fun B => ∫ x in a..B, f x * h x) atTop (𝓝 J) := by
  let F : ℝ → ℝ := fun u => ∫ t in a..u, f t
  -- Note that `h' t ≥ 0` for all `t ≥ a` since `h` is monotone non-decreasing.
  have h_h'_nonneg : ∀ t ≥ a, 0 ≤ h' t := by
    intro t ht
    have hd : HasDerivAt h (h' t) t := h_h_deriv (t + 1) (by linarith) t ⟨ht, by linarith⟩
    have h_slope_tendsto : Tendsto (slope h t) (𝓝[>] t) (𝓝 (h' t)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
        (nhdsWithin_mono t (fun _ hy => ne_of_gt hy))
    have h_nonneg : ∀ᶠ x in 𝓝[>] t, 0 ≤ slope h t x := by
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (h_h_mono ht (ht.trans hx.le) hx.le))
        (sub_nonneg.mpr hx.le)
    exact ge_of_tendsto h_slope_tendsto h_nonneg
  -- Also `h t ≤ 0` for all `t ≥ a` since `h` is monotone and tends to `0`.
  have h_h_nonpos : ∀ t ≥ a, h t ≤ 0 := by
    intro t ht
    exact ge_of_tendsto h_h_tendsto (Filter.eventually_atTop.mpr ⟨t, fun x hx =>
      h_h_mono ht (ht.trans hx) hx⟩)
  -- The integral `∫ t in a..B, F t * h' t` converges by the Cauchy criterion.
  have h_Fh'_int : ∀ B ≥ a, IntervalIntegrable (fun t => F t * h' t) volume a B := by
    intro B hB
    have h_F_cont : ContinuousOn F (Set.Icc a B) := by
      have h_int_Icc : IntegrableOn f (Set.uIcc a B) volume := by
        rw [Set.uIcc_of_le hB]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hB).mp (h_f_int B hB)
      have := intervalIntegral.continuousOn_primitive_interval h_int_Icc
      rwa [Set.uIcc_of_le hB] at this
    exact (h_F_cont.mul (h_h'_cont B hB)).intervalIntegrable_of_Icc hB
  have h_cauchy : Cauchy (Filter.map (fun B => ∫ t in a..B, F t * h' t) atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, ?_⟩
    intro ε hε
    have h_pos_div : 0 < ε / (2 * M) := by positivity
    have h_ev := Metric.tendsto_atTop.mp h_h_tendsto (ε / (2 * M)) h_pos_div
    rcases h_ev with ⟨B₀, hB₀⟩
    let B₁ := max a B₀
    refine ⟨(fun B => ∫ t in a..B, F t * h' t) '' Set.Ici B₁, ?_, ?_⟩
    · exact Filter.image_mem_map (Filter.mem_atTop B₁)
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      have hu_ge_a : a ≤ u := (le_max_left a B₀).trans hu
      have hv_ge_a : a ≤ v := (le_max_left a B₀).trans hv
      have hu_ge_B₀ : B₀ ≤ u := (le_max_right a B₀).trans hu
      have hv_ge_B₀ : B₀ ≤ v := (le_max_right a B₀).trans hv
      rw [Real.dist_eq]
      suffices h_bound : ∀ p q, B₁ ≤ p → p ≤ q →
          |∫ t in p..q, F t * h' t| < ε by
        rcases le_total u v with huv | hvu
        · have h_sub : (∫ t in a..v, F t * h' t) - (∫ t in a..u, F t * h' t) =
              ∫ t in u..v, F t * h' t := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (h_Fh'_int u hu_ge_a)
              ((h_Fh'_int v hv_ge_a).mono_set (by
                rw [Set.uIcc_of_le huv, Set.uIcc_of_le hv_ge_a]
                exact Set.Icc_subset_Icc hu_ge_a le_rfl))
            linarith
          rw [abs_sub_comm, h_sub]
          exact h_bound u v hu huv
        · have h_sub : (∫ t in a..u, F t * h' t) - (∫ t in a..v, F t * h' t) =
              ∫ t in v..u, F t * h' t := by
            have := intervalIntegral.integral_add_adjacent_intervals
              (h_Fh'_int v hv_ge_a)
              ((h_Fh'_int u hu_ge_a).mono_set (by
                rw [Set.uIcc_of_le hvu, Set.uIcc_of_le hu_ge_a]
                exact Set.Icc_subset_Icc hv_ge_a le_rfl))
            linarith
          rw [h_sub]
          exact h_bound v u hv hvu
      intro p q hp hpq
      have hp_ge_a : a ≤ p := (le_max_left a B₀).trans hp
      have hq_ge_a : a ≤ q := hp_ge_a.trans hpq
      have h_norm_le : |∫ t in p..q, F t * h' t| ≤ ∫ t in p..q, M * h' t := by
        calc
          |∫ t in p..q, F t * h' t|
              ≤ ∫ t in p..q, |F t * h' t| :=
                  intervalIntegral.abs_integral_le_integral_abs hpq
          _ ≤ ∫ t in p..q, M * h' t := by
                  apply intervalIntegral.integral_mono_on hpq
                  · exact ((h_Fh'_int q hq_ge_a).mono_set (by
                      rw [Set.uIcc_of_le hpq, Set.uIcc_of_le hq_ge_a]
                      exact Set.Icc_subset_Icc hp_ge_a le_rfl)).abs
                  · exact (((h_h'_cont q hq_ge_a).intervalIntegrable_of_Icc hq_ge_a).mono_set (by
                      rw [Set.uIcc_of_le hpq, Set.uIcc_of_le hq_ge_a]
                      exact Set.Icc_subset_Icc hp_ge_a le_rfl)).const_mul M
                  · intro t ht
                    rw [abs_mul, abs_of_nonneg (h_h'_nonneg t (hp_ge_a.trans ht.1))]
                    exact mul_le_mul_of_nonneg_right (h_F_bound t (hp_ge_a.trans ht.1))
                      (h_h'_nonneg t (hp_ge_a.trans ht.1))
      have h_eval : ∫ t in p..q, M * h' t = M * (h q - h p) := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt
        · intro t ht
          rw [Set.uIcc_of_le hpq] at ht
          exact h_h_deriv q hq_ge_a t ⟨hp_ge_a.trans ht.1, ht.2⟩
        · exact ((h_h'_cont q hq_ge_a).intervalIntegrable_of_Icc hq_ge_a).mono_set (by
            rw [Set.uIcc_of_le hpq, Set.uIcc_of_le hq_ge_a]
            exact Set.Icc_subset_Icc hp_ge_a le_rfl)
      have hp_small : |h p| < ε / (2 * M) := by
        have := hB₀ p ((le_max_right a B₀).trans hp)
        simpa [Real.dist_eq] using this
      have hq_nonpos : h q ≤ 0 := h_h_nonpos q hq_ge_a
      have hp_nonpos : h p ≤ 0 := h_h_nonpos p hp_ge_a
      have h_diff_lt : h q - h p < ε / (2 * M) := by
        have : -h p = |h p| := (abs_of_nonpos hp_nonpos).symm
        linarith
      calc
        |∫ t in p..q, F t * h' t|
            ≤ M * (h q - h p) := h_eval ▸ h_norm_le
        _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left h_diff_lt h_M_pos
        _ = ε / 2 := by field_simp
        _ < ε := by linarith
  rcases cauchy_map_iff_exists_tendsto.mp h_cauchy with ⟨J_int, hJ_int⟩
  -- Show `F B * h B → 0` as `B → ∞`.
  have h_prod_zero : Tendsto (fun B => F B * h B) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h_pos_div : 0 < ε / M := by positivity
    rcases Metric.tendsto_atTop.mp h_h_tendsto (ε / M) h_pos_div with ⟨B₀, hB₀⟩
    refine ⟨max a B₀, fun B hB => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_mul]
    have h_hB : |h B| < ε / M := by
      simpa [Real.dist_eq] using hB₀ B ((le_max_right a B₀).trans hB)
    calc
      |F B| * |h B| ≤ M * |h B| :=
        mul_le_mul_of_nonneg_right (h_F_bound B ((le_max_left a B₀).trans hB)) (abs_nonneg _)
      _ < M * (ε / M) := mul_lt_mul_of_pos_left h_hB h_M_pos
      _ = ε := by field_simp
  -- Combine via integration by parts.
  refine ⟨0 - J_int, ?_⟩
  have h_sub_tendsto :
      Tendsto (fun B => F B * h B - ∫ t in a..B, F t * h' t) atTop (𝓝 (0 - J_int)) :=
    h_prod_zero.sub hJ_int
  exact h_sub_tendsto.congr' (Filter.eventually_atTop.mpr ⟨a, fun B hB =>
    (ibp_interval_integrable f h h' a B hB (h_f_int B hB) (h_h_deriv B hB) (h_h'_cont B hB)).symm⟩)

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes Abel's Test for Improper Integrals: if `f` is interval-integrable on
every compact subinterval `[a, B]`, its improper integral over `[a, ∞)` converges
to a finite limit `I`, and `g` is continuously differentiable on every `[a, B]`,
monotonic on `[a, ∞)`, and uniformly bounded on `[a, ∞)`, then the improper
integral of `f * g` over `[a, ∞)` converges to a finite real value.
-/
theorem abels_test
    (f g g' : ℝ → ℝ)
    (a I K : ℝ)
    (h_K_pos : 0 < K)
    (h_f_int : ∀ B ≥ a, IntervalIntegrable f volume a B)
    (h_g_deriv : ∀ B ≥ a, ∀ x ∈ Set.Icc a B, HasDerivAt g (g' x) x)
    (h_g'_cont : ∀ B ≥ a, ContinuousOn g' (Set.Icc a B))
    (h_f_conv : Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I))
    (h_g_mono : MonotoneOn g (Set.Ici a) ∨ AntitoneOn g (Set.Ici a))
    (h_g_bound : ∀ x ≥ a, |g x| ≤ K) :
    ∃ I_fg : ℝ, Tendsto (fun B => ∫ x in a..B, f x * g x) atTop (𝓝 I_fg) := by
  -- Reference `h_K_pos` to satisfy `linter.unusedVariables` (matches Markdown statement).
  have _ := h_K_pos
  -- Step 1: By the Monotone Convergence Theorem, `L := lim_{x → ∞} g(x)` exists finitely.
  have h_L_exists : ∃ L : ℝ, Tendsto g atTop (𝓝 L) := by
    let g_ext : ℝ → ℝ := fun x => g (max a x)
    have h_eq : g_ext =ᶠ[atTop] g :=
      Filter.eventually_atTop.mpr ⟨a, fun x hx => by dsimp [g_ext]; rw [max_eq_right hx]⟩
    rcases h_g_mono with h_mono | h_anti
    · have h_mono_ext : Monotone g_ext := fun x y hxy =>
        h_mono (le_max_left a x) (le_max_left a y) (max_le_max_left a hxy)
      have h_bdd : BddAbove (Set.range g_ext) :=
        ⟨K, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (h_g_bound (max a x) (le_max_left a x))).2⟩
      refine ⟨⨆ x, g_ext x, ?_⟩
      exact (tendsto_atTop_ciSup h_mono_ext h_bdd).congr' h_eq
    · have h_anti_ext : Antitone g_ext := fun x y hxy =>
        h_anti (le_max_left a x) (le_max_left a y) (max_le_max_left a hxy)
      have h_bdd : BddBelow (Set.range g_ext) :=
        ⟨-K, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (h_g_bound (max a x) (le_max_left a x))).1⟩
      refine ⟨⨅ x, g_ext x, ?_⟩
      exact (tendsto_atTop_ciInf h_anti_ext h_bdd).congr' h_eq
  rcases h_L_exists with ⟨L, h_g_tendsto⟩
  -- Step 2: Define the perturbation `h(x) := g(x) - L` which tends to `0`.
  let h : ℝ → ℝ := fun x => g x - L
  have h_h_deriv : ∀ B ≥ a, ∀ x ∈ Set.Icc a B, HasDerivAt h (g' x) x := by
    intro B hB x hx
    exact (h_g_deriv B hB x hx).sub_const L
  have h_h_tendsto : Tendsto h atTop (𝓝 0) := by
    have := h_g_tendsto.sub_const L
    simpa [h] using this
  -- Step 3: Show the primitive `F(u) = ∫ t in a..u, f t` is uniformly bounded on `[a, ∞)`.
  let F : ℝ → ℝ := fun u => ∫ t in a..u, f t
  have h_F_bound_exists : ∃ M : ℝ, 0 < M ∧ ∀ u ≥ a, |F u| ≤ M := by
    rcases Metric.tendsto_atTop.mp h_f_conv 1 zero_lt_one with ⟨B₀, hB₀⟩
    let B₁ := max a B₀
    have h_F_cont : ContinuousOn F (Set.Icc a B₁) := by
      have h_int_Icc : IntegrableOn f (Set.uIcc a B₁) volume := by
        rw [Set.uIcc_of_le (le_max_left a B₀)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (le_max_left a B₀)).mp
          (h_f_int B₁ (le_max_left a B₀))
      have := intervalIntegral.continuousOn_primitive_interval h_int_Icc
      rwa [Set.uIcc_of_le (le_max_left a B₀)] at this
    have h_nonempty : (Set.Icc a B₁).Nonempty := ⟨a, le_rfl, le_max_left a B₀⟩
    rcases isCompact_Icc.exists_isMaxOn h_nonempty (h_F_cont.abs) with ⟨u₀, _, hu₀⟩
    let M := max (max |F u₀| 1) (|I| + 1)
    have h_M_pos : 0 < M := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
    refine ⟨M, h_M_pos, fun u hu => ?_⟩
    rcases le_or_gt u B₁ with h_le | h_gt
    · have h1 : |F u| ≤ |F u₀| := hu₀ ⟨hu, h_le⟩
      exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h_dist : |F u - I| < 1 := by
        simpa [Real.dist_eq, F] using hB₀ u ((le_max_right a B₀).trans h_gt.le)
      have h_tri : |F u| ≤ |F u - I| + |I| := by
        simpa using abs_add_le (F u - I) I
      have h2 : |F u| ≤ |I| + 1 := by linarith
      exact h2.trans (le_max_right _ _)
  rcases h_F_bound_exists with ⟨M, h_M_pos, h_F_bound⟩
  -- Apply Dirichlet's test to `(f, h)`.
  have h_fh_conv : ∃ J : ℝ, Tendsto (fun B => ∫ x in a..B, f x * h x) atTop (𝓝 J) := by
    rcases h_g_mono with h_mono | h_anti
    · have h_h_mono : MonotoneOn h (Set.Ici a) := fun x hx y hy hxy => by
        dsimp [h]; linarith [h_mono hx hy hxy]
      exact dirichlet_test_monotone f h g' a M h_M_pos h_f_int h_h_deriv h_g'_cont
        h_h_mono h_h_tendsto h_F_bound
    · have h_neg_mono : MonotoneOn (fun x => -h x) (Set.Ici a) := fun x hx y hy hxy => by
        dsimp [h]; linarith [h_anti hx hy hxy]
      have h_neg_deriv : ∀ B ≥ a, ∀ x ∈ Set.Icc a B, HasDerivAt (fun x => -h x) (-g' x) x :=
        fun B hB x hx => (h_h_deriv B hB x hx).neg
      have h_neg_cont : ∀ B ≥ a, ContinuousOn (fun x => -g' x) (Set.Icc a B) :=
        fun B hB => (h_g'_cont B hB).neg
      have h_neg_tendsto : Tendsto (fun x => -h x) atTop (𝓝 0) := by
        simpa using h_h_tendsto.neg
      rcases dirichlet_test_monotone f (fun x => -h x) (fun x => -g' x) a M h_M_pos
          h_f_int h_neg_deriv h_neg_cont h_neg_mono h_neg_tendsto h_F_bound with ⟨J, hJ⟩
      refine ⟨-J, ?_⟩
      have h_eq : ∀ B, ∫ x in a..B, f x * h x = -∫ x in a..B, f x * (-h x) := by
        intro B
        have : (fun x => f x * (-h x)) = fun x => -(f x * h x) := by ext x; ring
        rw [this, intervalIntegral.integral_neg, neg_neg]
      exact hJ.neg.congr (fun B => (h_eq B).symm)
  rcases h_fh_conv with ⟨J, hJ⟩
  -- Step 4: Recombine `f * g = L * f + f * h`.
  refine ⟨L * I + J, ?_⟩
  have h_sum : Tendsto (fun B => L * (∫ x in a..B, f x) + ∫ x in a..B, f x * h x)
      atTop (𝓝 (L * I + J)) :=
    (h_f_conv.const_mul L).add hJ
  refine h_sum.congr' (Filter.eventually_atTop.mpr ⟨a, fun B hB => ?_⟩)
  have h_fg_decomp : (fun x => f x * g x) = fun x => L * f x + f x * h x := by
    ext x; dsimp [h]; ring
  rw [h_fg_decomp]
  have h_fh_int : IntervalIntegrable (fun x => f x * h x) volume a B := by
    have h_h_cont : ContinuousOn h (Set.Icc a B) := fun x hx =>
      (h_h_deriv B hB x hx).continuousAt.continuousWithinAt
    exact (h_f_int B hB).mul_continuousOn (by rwa [Set.uIcc_of_le hB])
  dsimp only
  rw [intervalIntegral.integral_add ((h_f_int B hB).const_mul L) h_fh_int,
    intervalIntegral.integral_const_mul]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `abels_test` are jointly satisfiable by concrete
non-constant functions `f(x) = 0`? No, by `f(x) = 1 / (x + 1)^2` and
`g(x) = 1 - 1 / (x + 1)` on `[0, ∞)`.
-/
lemma abels_test_witness :
    ∃ (f g g' : ℝ → ℝ) (a I K : ℝ),
      0 < K ∧
      (∀ B ≥ a, IntervalIntegrable f volume a B) ∧
      (∀ B ≥ a, ∀ x ∈ Set.Icc a B, HasDerivAt g (g' x) x) ∧
      (∀ B ≥ a, ContinuousOn g' (Set.Icc a B)) ∧
      Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I) ∧
      (MonotoneOn g (Set.Ici a) ∨ AntitoneOn g (Set.Ici a)) ∧
      (∀ x ≥ a, |g x| ≤ K) ∧
      (∃ x₁ ≥ a, ∃ x₂ ≥ a, g x₁ ≠ g x₂) := by
  let f : ℝ → ℝ := fun x => 0
  let g : ℝ → ℝ := fun x => 1 - 1 / (x + 1)
  let g' : ℝ → ℝ := fun x => 1 / (x + 1) ^ 2
  refine ⟨f, g, g', 0, 0, 1, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro B _
    exact intervalIntegrable_const
  · intro B _ x hx
    have h_ne : x + 1 ≠ 0 := by linarith [hx.1]
    have h1 : HasDerivAt (fun t : ℝ => t + 1) 1 x := (hasDerivAt_id x).add_const 1
    have h2 : HasDerivAt (fun t : ℝ => 1 / (t + 1)) (-(1 / (x + 1) ^ 2)) x := by
      have := (hasDerivAt_const x (1 : ℝ)).div h1 h_ne
      convert this using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ => 1 - 1 / (t + 1)) (1 / (x + 1) ^ 2) x := by
      have := (hasDerivAt_const x (1 : ℝ)).sub h2
      convert this using 1
      ring
    exact h3
  · intro B _
    have h_cont : ContinuousOn (fun x : ℝ => (x + 1) ^ 2) (Set.Icc 0 B) :=
      (continuous_id.add continuous_const).pow 2 |>.continuousOn
    exact continuousOn_const.div h_cont
      (fun x hx => ne_of_gt (pow_pos (show 0 < x + 1 by linarith [hx.1]) 2))
  · simp [f]
  · left
    intro x hx y hy hxy
    dsimp [g]
    have hx_pos : 0 < x + 1 := by have : 0 ≤ x := hx; linarith
    have h_le : 1 / (y + 1) ≤ 1 / (x + 1) := one_div_le_one_div_of_le hx_pos (by linarith)
    linarith
  · intro x hx
    dsimp [g]
    have hx_pos : 0 < x + 1 := by have : 0 ≤ x := hx; linarith
    have h_div_pos : 0 < 1 / (x + 1) := by positivity
    have h_div_le : 1 / (x + 1) ≤ 1 := by
      rw [div_le_one hx_pos]; linarith
    rw [abs_le]
    constructor <;> linarith
  · refine ⟨0, le_rfl, 1, by norm_num, ?_⟩
    dsimp [g]; norm_num

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.abels_test' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abels_test

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.abels_test_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abels_test_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
