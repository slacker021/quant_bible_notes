-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Applications of Differentiation
# Target: Legendre-Fenchel Duality and Conjugate Convexity
# Markdown Proof: [[Proof of the Legendre-Fenchel Duality and Conjugate Convexity]]
# Signature Fidelity Note: An interval $I \subset \mathbb{R}$ is represented by `I : Set ℝ`
  with `Convex ℝ I` (and `IsOpen I` in Part 4). The extended-real condition $f^*(t) < +\infty$
  is encoded in $\mathbb{R}$ as `BddAbove ((fun x => t * x - f x) '' I)`, and the supremum
  is `sSup`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

open Filter Topology

-- Zone 3: Core Definitions

/-- The Legendre-Fenchel conjugate (Legendre transform) of `f` over `I ⊆ ℝ`. -/
noncomputable def legendreConjugate (I : Set ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  sSup ((fun x => t * x - f x) '' I)

/-- The effective dual domain `I^* = {t ∈ ℝ | f^*(t) < +∞}`. -/
def dualDomain (I : Set ℝ) (f : ℝ → ℝ) : Set ℝ :=
  {t : ℝ | BddAbove ((fun x => t * x - f x) '' I)}

/-- The Legendre-Fenchel biconjugate `(f^*)^*` of `f` over `I ⊆ ℝ`. -/
noncomputable def legendreBiconjugate (I : Set ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  legendreConjugate (dualDomain I f) (legendreConjugate I f) x

-- Zone 4: Supporting Helper Lemmas

/-- Slope monotonicity for a convex function on `I ⊆ ℝ`: if `x < y < z` are in `I`,
then `slope f x y ≤ slope f y z`. -/
private lemma convexOn_slope_le_slope
    {I : Set ℝ} {f : ℝ → ℝ} (hconv : ConvexOn ℝ I f)
    {x y z : ℝ} (hx : x ∈ I) (_hy : y ∈ I) (hz : z ∈ I)
    (hxy : x < y) (hyz : y < z) :
    slope f x y ≤ slope f y z := by
  have hxz : x < z := lt_trans hxy hyz
  have hpos_xy : 0 < y - x := sub_pos.mpr hxy
  have hpos_yz : 0 < z - y := sub_pos.mpr hyz
  have hpos_xz : 0 < z - x := sub_pos.mpr hxz
  let a : ℝ := (z - y) / (z - x)
  let b : ℝ := (y - x) / (z - x)
  have ha : 0 ≤ a := div_nonneg (le_of_lt hpos_yz) (le_of_lt hpos_xz)
  have hb : 0 ≤ b := div_nonneg (le_of_lt hpos_xy) (le_of_lt hpos_xz)
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [ne_of_gt hpos_xz]
    ring
  have hcomb : a • x + b • z = y := by
    dsimp only [a, b, smul_eq_mul]
    field_simp [ne_of_gt hpos_xz]
    ring
  have hineq : f y ≤ a * f x + b * f z := by
    rw [← hcomb]
    simpa [smul_eq_mul] using hconv.2 hx hz ha hb hab
  have hmul : f y * (z - x) ≤ (z - y) * f x + (y - x) * f z := by
    have : f y ≤ ((z - y) * f x + (y - x) * f z) / (z - x) := by
      convert hineq using 1
      dsimp only [a, b]
      ring
    exact (le_div_iff₀ hpos_xz).mp this
  rw [slope_def_field, slope_def_field, div_le_div_iff₀ hpos_xy hpos_yz]
  nlinarith

/-- Every interior point of a convex function on `I ⊆ ℝ` admits a supporting line. -/
private lemma exists_supporting_slope_of_mem_interior
    {I : Set ℝ} {f : ℝ → ℝ} (hconv : ConvexOn ℝ I f)
    {x₀ : ℝ} (hx₀ : x₀ ∈ interior I) :
    ∃ s : ℝ, ∀ x ∈ I, f x₀ + s * (x - x₀) ≤ f x := by
  have hI_nhds : I ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hI_nhds
  have hl_mem : x₀ - ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show x₀ - ε / 2 - x₀ = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]
    linarith)
  have hr_mem : x₀ + ε / 2 ∈ I := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show x₀ + ε / 2 - x₀ = ε / 2 by ring, abs_of_pos (half_pos hε)]
    linarith)
  have hx₀_mem : x₀ ∈ I := interior_subset hx₀
  have hl_lt : x₀ - ε / 2 < x₀ := by linarith
  have hr_gt : x₀ < x₀ + ε / 2 := by linarith
  let S : Set ℝ := (fun y => slope f y x₀) '' (I ∩ Set.Iio x₀)
  have hS_ne : S.Nonempty := ⟨slope f (x₀ - ε / 2) x₀, x₀ - ε / 2, ⟨hl_mem, hl_lt⟩, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨slope f x₀ (x₀ + ε / 2), ?_⟩
    rintro _ ⟨y, ⟨hy_mem, hy_lt⟩, rfl⟩
    exact convexOn_slope_le_slope hconv hy_mem hx₀_mem hr_mem hy_lt hr_gt
  refine ⟨sSup S, fun x hx => ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · have hle : slope f x x₀ ≤ sSup S := le_csSup hS_bdd ⟨x, ⟨hx, hlt⟩, rfl⟩
    rw [slope_def_field] at hle
    have hpos : 0 < x₀ - x := sub_pos.mpr hlt
    have hmul : f x₀ - f x ≤ sSup S * (x₀ - x) := (div_le_iff₀ hpos).mp hle
    linarith
  · simp
  · have hle : sSup S ≤ slope f x₀ x := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨y, ⟨hy_mem, hy_lt⟩, rfl⟩
      exact convexOn_slope_le_slope hconv hy_mem hx₀_mem hx hy_lt hgt
    rw [slope_def_field] at hle
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt
    have hmul : sSup S * (x - x₀) ≤ f x - f x₀ := (le_div_iff₀ hpos).mp hle
    linarith

/-- Strict supporting tangent inequality for a strictly convex differentiable function
on an open convex set `I ⊆ ℝ`. -/
private lemma strict_supporting_tangent
    {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I)
    (hstrict : StrictConvexOn ℝ I f)
    (hdiff : DifferentiableOn ℝ f I)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ I) (hx : x ∈ I) (hne : x ≠ x₀) :
    f x₀ + deriv f x₀ * (x - x₀) < f x := by
  have hconv : ConvexOn ℝ I f := hstrict.convexOn
  have hdiff_at : DifferentiableAt ℝ f x₀ := (hdiff x₀ hx₀).differentiableAt (hI_open.mem_nhds hx₀)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let m : ℝ := (x + x₀) / 2
    have hm_gt : x < m := by dsimp [m]; linarith
    have hm_lt : m < x₀ := by dsimp [m]; linarith
    have hm_mem : m ∈ I := by
      have : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x₀ = m := by dsimp [m]; ring
      rw [← this]
      exact hstrict.1 hx hx₀ (by norm_num) (by norm_num) (by norm_num)
    have hmid_lt : f m < (1 / 2 : ℝ) * f x + (1 / 2 : ℝ) * f x₀ := by
      have : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • x₀ = m := by dsimp [m]; ring
      rw [← this]
      exact hstrict.2 hx hx₀ hne (by norm_num) (by norm_num) (by norm_num)
    have hslope_lt : slope f x x₀ < slope f m x₀ := by
      rw [slope_def_field, slope_def_field]
      have hpos1 : 0 < x₀ - x := sub_pos.mpr hlt
      have hpos2 : 0 < x₀ - m := sub_pos.mpr hm_lt
      rw [div_lt_div_iff₀ hpos1 hpos2]
      dsimp only [m] at hpos2 ⊢
      nlinarith
    have hbound : ∀ᶠ y in 𝓝[<] x₀, slope f m x₀ ≤ slope f x₀ y := by
      have hmem : Set.Ioo m x₀ ∈ 𝓝[<] x₀ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Set.Ioi m, isOpen_Ioi.mem_nhds hm_lt, fun z hz => ⟨hz.1, hz.2⟩⟩
      filter_upwards [hmem] with y hy
      have hy_mem : y ∈ I := by
        have h1 : 0 < x₀ - m := sub_pos.mpr hm_lt
        let a : ℝ := (x₀ - y) / (x₀ - m)
        let b : ℝ := (y - m) / (x₀ - m)
        have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (le_of_lt hy.2)) (le_of_lt h1)
        have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (le_of_lt hy.1)) (le_of_lt h1)
        have hab : a + b = 1 := by dsimp [a, b]; field_simp [ne_of_gt h1]; ring
        have hcomb : a • m + b • x₀ = y := by dsimp [a, b, smul_eq_mul]; field_simp [ne_of_gt h1]; ring
        rw [← hcomb]
        exact hstrict.1 hm_mem hx₀ ha hb hab
      rw [slope_comm f x₀ y]
      have h1 := convexOn_slope_le_slope hconv hm_mem hy_mem hx₀ hy.1 hy.2
      rw [slope_def_field, slope_def_field] at h1 ⊢
      have hp1 : 0 < y - m := sub_pos.mpr hy.1
      have hp2 : 0 < x₀ - y := sub_pos.mpr hy.2
      have hp3 : 0 < x₀ - m := sub_pos.mpr hm_lt
      rw [div_le_div_iff₀ hp1 hp2] at h1
      rw [div_le_div_iff₀ hp3 hp2]
      nlinarith
    have htend : Tendsto (slope f x₀) (𝓝[<] x₀) (𝓝 (deriv f x₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff_at.hasDerivAt).mono_left
        (nhdsWithin_mono x₀ (fun _ hy => ne_of_lt hy))
    have hle : slope f m x₀ ≤ deriv f x₀ := ge_of_tendsto htend hbound
    have hlt_deriv : slope f x x₀ < deriv f x₀ := lt_of_lt_of_le hslope_lt hle
    rw [slope_def_field] at hlt_deriv
    have hpos : 0 < x₀ - x := sub_pos.mpr hlt
    have hmul : f x₀ - f x < deriv f x₀ * (x₀ - x) := (div_lt_iff₀ hpos).mp hlt_deriv
    linarith
  · let m : ℝ := (x₀ + x) / 2
    have hm_gt : x₀ < m := by dsimp [m]; linarith
    have hm_lt : m < x := by dsimp [m]; linarith
    have hm_mem : m ∈ I := by
      have : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x = m := by dsimp [m]; ring
      rw [← this]
      exact hstrict.1 hx₀ hx (by norm_num) (by norm_num) (by norm_num)
    have hmid_lt : f m < (1 / 2 : ℝ) * f x₀ + (1 / 2 : ℝ) * f x := by
      have : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x = m := by dsimp [m]; ring
      rw [← this]
      exact hstrict.2 hx₀ hx hne.symm (by norm_num) (by norm_num) (by norm_num)
    have hslope_lt : slope f x₀ m < slope f x₀ x := by
      rw [slope_def_field, slope_def_field]
      have hpos1 : 0 < m - x₀ := sub_pos.mpr hm_gt
      have hpos2 : 0 < x - x₀ := sub_pos.mpr hgt
      rw [div_lt_div_iff₀ hpos1 hpos2]
      dsimp only [m] at hpos1 ⊢
      nlinarith
    have hbound : ∀ᶠ y in 𝓝[>] x₀, slope f x₀ y ≤ slope f x₀ m := by
      have hmem : Set.Ioo x₀ m ∈ 𝓝[>] x₀ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Set.Iio m, isOpen_Iio.mem_nhds hm_gt, fun z hz => ⟨hz.2, hz.1⟩⟩
      filter_upwards [hmem] with y hy
      have hy_mem : y ∈ I := by
        have h1 : 0 < m - x₀ := sub_pos.mpr hm_gt
        let a : ℝ := (m - y) / (m - x₀)
        let b : ℝ := (y - x₀) / (m - x₀)
        have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (le_of_lt hy.2)) (le_of_lt h1)
        have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (le_of_lt hy.1)) (le_of_lt h1)
        have hab : a + b = 1 := by dsimp [a, b]; field_simp [ne_of_gt h1]; ring
        have hcomb : a • x₀ + b • m = y := by dsimp [a, b, smul_eq_mul]; field_simp [ne_of_gt h1]; ring
        rw [← hcomb]
        exact hstrict.1 hx₀ hm_mem ha hb hab
      have h1 := convexOn_slope_le_slope hconv hx₀ hy_mem hm_mem hy.1 hy.2
      rw [slope_def_field, slope_def_field] at h1 ⊢
      have hp1 : 0 < y - x₀ := sub_pos.mpr hy.1
      have hp2 : 0 < m - y := sub_pos.mpr hy.2
      have hp3 : 0 < m - x₀ := sub_pos.mpr hm_gt
      rw [div_le_div_iff₀ hp1 hp2] at h1
      rw [div_le_div_iff₀ hp1 hp3]
      nlinarith
    have htend : Tendsto (slope f x₀) (𝓝[>] x₀) (𝓝 (deriv f x₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff_at.hasDerivAt).mono_left
        (nhdsWithin_mono x₀ (fun _ hy => ne_of_gt hy))
    have hle : deriv f x₀ ≤ slope f x₀ m := le_of_tendsto htend hbound
    have hlt_deriv : deriv f x₀ < slope f x₀ x := lt_of_le_of_lt hle hslope_lt
    rw [slope_def_field] at hlt_deriv
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt
    have hmul : deriv f x₀ * (x - x₀) < f x - f x₀ := (lt_div_iff₀ hpos).mp hlt_deriv
    linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/-- **Part 1 (Conjugate Convexity):** The effective dual domain `I^*` is convex, and
the Legendre-Fenchel conjugate `f^*` is convex on `I^*`. -/
theorem legendreConjugate_convexOn
    (I : Set ℝ) (f : ℝ → ℝ) (hI_ne : I.Nonempty) :
    ConvexOn ℝ (dualDomain I f) (legendreConjugate I f) := by
  have hbound : ∀ {t₁ t₂ a b : ℝ},
      t₁ ∈ dualDomain I f → t₂ ∈ dualDomain I f →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ x ∈ I, (a * t₁ + b * t₂) * x - f x ≤
        a * legendreConjugate I f t₁ + b * legendreConjugate I f t₂ := by
    intro t₁ t₂ a b ht₁ ht₂ ha hb hab x hx
    have h1 : t₁ * x - f x ≤ legendreConjugate I f t₁ :=
      le_csSup ht₁ ⟨x, hx, rfl⟩
    have h2 : t₂ * x - f x ≤ legendreConjugate I f t₂ :=
      le_csSup ht₂ ⟨x, hx, rfl⟩
    have hlin : (a * t₁ + b * t₂) * x - f x = a * (t₁ * x - f x) + b * (t₂ * x - f x) := by
      calc (a * t₁ + b * t₂) * x - f x
          = (a * t₁ + b * t₂) * x - (a + b) * f x := by rw [hab, one_mul]
        _ = a * (t₁ * x - f x) + b * (t₂ * x - f x) := by ring
    rw [hlin]
    nlinarith
  refine ⟨?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    refine ⟨a * legendreConjugate I f t₁ + b * legendreConjugate I f t₂, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hbound ht₁ ht₂ ha hb hab x hx
  · intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    refine csSup_le (hI_ne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hbound ht₁ ht₂ ha hb hab x hx

/-- **Part 2 (Fenchel-Young Inequality):** For every `x ∈ I` and `t ∈ I^*`,
`x * t ≤ f x + f^*(t)`. -/
theorem fenchel_young_ineq
    (I : Set ℝ) (f : ℝ → ℝ)
    {x t : ℝ} (hx : x ∈ I) (ht : t ∈ dualDomain I f) :
    x * t ≤ f x + legendreConjugate I f t := by
  have hle : t * x - f x ≤ legendreConjugate I f t :=
    le_csSup ht ⟨x, hx, rfl⟩
  linarith

/-- Helper: If `f` has a supporting line of slope `s` at `x₀ ∈ I`, then `s ∈ I^*` and
`f(x₀) ≤ (f^*)^*(x₀)`. -/
private lemma biconjugate_ge_of_supporting_slope
    {I : Set ℝ} {f : ℝ → ℝ}
    {x₀ s : ℝ} (hx₀ : x₀ ∈ I)
    (hsupp : ∀ x ∈ I, f x₀ + s * (x - x₀) ≤ f x) :
    f x₀ ≤ legendreBiconjugate I f x₀ := by
  have hbdd_s : s ∈ dualDomain I f := by
    refine ⟨s * x₀ - f x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    linarith [hsupp x hx]
  have hconj_le : legendreConjugate I f s ≤ s * x₀ - f x₀ := by
    refine csSup_le ⟨s * x₀ - f x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    linarith [hsupp x hx]
  have hbdd_bi : BddAbove ((fun t => x₀ * t - legendreConjugate I f t) '' dualDomain I f) := by
    refine ⟨f x₀, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    linarith [fenchel_young_ineq I f hx₀ ht]
  have hge : x₀ * s - legendreConjugate I f s ≤ legendreBiconjugate I f x₀ :=
    le_csSup hbdd_bi ⟨s, hbdd_s, rfl⟩
  linarith

/-- **Part 3 (Fenchel-Moreau Biconjugation):** If `f` is convex and continuous on a
convex set `I ⊆ ℝ`, then `(f^*)^*(x) = f(x)` for every `x ∈ I`. -/
theorem legendreBiconjugate_eq
    (I : Set ℝ) (f : ℝ → ℝ)
    (hI_conv : Convex ℝ I)
    (hconv : ConvexOn ℝ I f)
    (hcont : ContinuousOn f I)
    {x₀ : ℝ} (hx₀ : x₀ ∈ I) :
    legendreBiconjugate I f x₀ = f x₀ := by
  -- First, handle the case where x₀ is in the interior of I
  by_cases hint : x₀ ∈ interior I
  · obtain ⟨s, hsupp⟩ := exists_supporting_slope_of_mem_interior hconv hint
    have hge : f x₀ ≤ legendreBiconjugate I f x₀ :=
      biconjugate_ge_of_supporting_slope hx₀ hsupp
    have hbdd_s : s ∈ dualDomain I f := by
      refine ⟨s * x₀ - f x₀, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      linarith [hsupp x hx]
    have hle : legendreBiconjugate I f x₀ ≤ f x₀ := by
      refine csSup_le ⟨x₀ * s - legendreConjugate I f s, s, hbdd_s, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [fenchel_young_ineq I f hx₀ ht]
    exact le_antisymm hle hge
  -- Next, handle the singleton case I = {x₀}
  by_cases hsub : ∀ x ∈ I, x = x₀
  · have h0_mem : (0 : ℝ) ∈ dualDomain I f := by
      refine ⟨-f x₀, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [hsub x hx]; ring_nf; rfl
    have hsupp : ∀ x ∈ I, f x₀ + 0 * (x - x₀) ≤ f x := by
      intro x hx; rw [hsub x hx]; simp
    have hge : f x₀ ≤ legendreBiconjugate I f x₀ :=
      biconjugate_ge_of_supporting_slope hx₀ hsupp
    have hle : legendreBiconjugate I f x₀ ≤ f x₀ := by
      refine csSup_le ⟨x₀ * 0 - legendreConjugate I f 0, 0, h0_mem, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [fenchel_young_ineq I f hx₀ ht]
    exact le_antisymm hle hge
  -- Otherwise, I has another point y ≠ x₀, so x₀ is either a left or right endpoint of I.
  push Not at hsub
  obtain ⟨y, hy_mem, hy_ne⟩ := hsub
  rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
  · -- Right endpoint case: ∀ x ∈ I, x ≤ x₀
    have hright : ∀ x ∈ I, x ≤ x₀ := by
      intro x hx
      by_contra hgt
      push Not at hgt
      have : x₀ ∈ interior I := by
        refine mem_interior.mpr ⟨Set.Ioo y x, ?_, isOpen_Ioo, ⟨hy_lt, hgt⟩⟩
        intro z hz
        exact hI_conv.ordConnected.out hy_mem hx ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      exact hint this
    -- Sequence x_n ∈ (y, x₀) converging to x₀ from the left
    let xn : ℕ → ℝ := fun n => x₀ - (x₀ - y) / ((n : ℝ) + 2)
    have hxn_gt : ∀ n, y < xn n := by
      intro n
      dsimp [xn]
      have hpos : (0 : ℝ) < x₀ - y := sub_pos.mpr hy_lt
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_lt_self hpos hden]
    have hxn_lt : ∀ n, xn n < x₀ := by
      intro n
      dsimp [xn]
      have hpos : 0 < (x₀ - y) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hy_lt) (by positivity)
      linarith
    have hxn_int : ∀ n, xn n ∈ interior I := by
      intro n
      refine mem_interior.mpr ⟨Set.Ioo y x₀, ?_, isOpen_Ioo, ⟨hxn_gt n, hxn_lt n⟩⟩
      intro z hz
      exact hI_conv.ordConnected.out hy_mem hx₀ ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    have hxn_mem : ∀ n, xn n ∈ I := fun n => interior_subset (hxn_int n)
    have hxn_tend : Tendsto xn atTop (𝓝 x₀) := by
      dsimp [xn]
      have h0 : Tendsto (fun n : ℕ => (x₀ - y) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub h0
    -- Choose a supporting slope s_n at each x_n
    have hex : ∀ n, ∃ s : ℝ, ∀ x ∈ I, f (xn n) + s * (x - xn n) ≤ f x :=
      fun n => exists_supporting_slope_of_mem_interior hconv (hxn_int n)
    choose sn hsn using hex
    have hsn_dom : ∀ n, sn n ∈ dualDomain I f := by
      intro n
      refine ⟨sn n * xn n - f (xn n), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      linarith [hsn n x hx]
    have hle : legendreBiconjugate I f x₀ ≤ f x₀ := by
      refine csSup_le ⟨x₀ * sn 0 - legendreConjugate I f (sn 0), sn 0, hsn_dom 0, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [fenchel_young_ineq I f hx₀ ht]
    have hge : f x₀ ≤ legendreBiconjugate I f x₀ := by
      have hbdd_bi : BddAbove ((fun t => x₀ * t - legendreConjugate I f t) '' dualDomain I f) := by
        refine ⟨f x₀, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        linarith [fenchel_young_ineq I f hx₀ ht]
      have hstep : ∀ n, f (xn n) + sn n * (x₀ - xn n) ≤ legendreBiconjugate I f x₀ := by
        intro n
        have hconj_le : legendreConjugate I f (sn n) ≤ sn n * xn n - f (xn n) := by
          refine csSup_le ⟨sn n * xn n - f (xn n), xn n, hxn_mem n, rfl⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          linarith [hsn n x hx]
        have hbi : x₀ * sn n - legendreConjugate I f (sn n) ≤ legendreBiconjugate I f x₀ :=
          le_csSup hbdd_bi ⟨sn n, hsn_dom n, rfl⟩
        linarith
      by_cases hpos : ∃ N, 0 ≤ sn N
      · obtain ⟨N, hN⟩ := hpos
        have hsn_mono : Monotone sn := by
          intro i j hij
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · have hx_lt : xn i < xn j := by
              dsimp [xn]
              have h1 : (0 : ℝ) < x₀ - y := sub_pos.mpr hy_lt
              have h2 : (i : ℝ) + 2 < (j : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hlt 2
              have h3 : (x₀ - y) / ((j : ℝ) + 2) < (x₀ - y) / ((i : ℝ) + 2) :=
                div_lt_div_of_pos_left h1 (by positivity) h2
              linarith
            have h1 := hsn i (xn j) (hxn_mem j)
            have h2 := hsn j (xn i) (hxn_mem i)
            nlinarith
        have hfxn_le : ∀ n ≥ N, f (xn n) ≤ legendreBiconjugate I f x₀ := by
          intro n hn
          have hsn_nn : 0 ≤ sn n := le_trans hN (hsn_mono hn)
          have hdx_nn : 0 ≤ x₀ - xn n := sub_nonneg.mpr (le_of_lt (hxn_lt n))
          nlinarith [hstep n]
        have hfxn_tend : Tendsto (fun n => f (xn n)) atTop (𝓝 (f x₀)) :=
          (hcont x₀ hx₀).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_tend
              (Eventually.of_forall hxn_mem))
        exact le_of_tendsto hfxn_tend (eventually_atTop.mpr ⟨N, hfxn_le⟩)
      · push Not at hpos
        have hsn_mono : Monotone sn := by
          intro i j hij
          rcases eq_or_lt_of_le hij with rfl | hlt
          · exact le_rfl
          · have hx_lt : xn i < xn j := by
              dsimp [xn]
              have h1 : (0 : ℝ) < x₀ - y := sub_pos.mpr hy_lt
              have h2 : (i : ℝ) + 2 < (j : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hlt 2
              have h3 : (x₀ - y) / ((j : ℝ) + 2) < (x₀ - y) / ((i : ℝ) + 2) :=
                div_lt_div_of_pos_left h1 (by positivity) h2
              linarith
            have h1 := hsn i (xn j) (hxn_mem j)
            have h2 := hsn j (xn i) (hxn_mem i)
            nlinarith
        have hsn_bdd : BddAbove (Set.range sn) := ⟨0, by rintro _ ⟨n, rfl⟩; exact le_of_lt (hpos n)⟩
        let s : ℝ := ⨆ n, sn n
        have hsn_tend : Tendsto sn atTop (𝓝 s) := tendsto_atTop_ciSup hsn_mono hsn_bdd
        have hfxn_tend : Tendsto (fun n => f (xn n)) atTop (𝓝 (f x₀)) :=
          (hcont x₀ hx₀).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_tend
              (Eventually.of_forall hxn_mem))
        have hsupp_s : ∀ x ∈ I, f x₀ + s * (x - x₀) ≤ f x := by
          intro x hx
          have hlhs_tend : Tendsto (fun n => f (xn n) + sn n * (x - xn n)) atTop
              (𝓝 (f x₀ + s * (x - x₀))) :=
            hfxn_tend.add (hsn_tend.mul (tendsto_const_nhds.sub hxn_tend))
          exact le_of_tendsto hlhs_tend (Eventually.of_forall (fun n => hsn n x hx))
        exact biconjugate_ge_of_supporting_slope hx₀ hsupp_s
    exact le_antisymm hle hge
  · -- Left endpoint case: ∀ x ∈ I, x₀ ≤ x
    have hleft : ∀ x ∈ I, x₀ ≤ x := by
      intro x hx
      by_contra hlt
      push Not at hlt
      have : x₀ ∈ interior I := by
        refine mem_interior.mpr ⟨Set.Ioo x y, ?_, isOpen_Ioo, ⟨hlt, hy_gt⟩⟩
        intro z hz
        exact hI_conv.ordConnected.out hx hy_mem ⟨le_of_lt hz.1, le_of_lt hz.2⟩
      exact hint this
    let xn : ℕ → ℝ := fun n => x₀ + (y - x₀) / ((n : ℝ) + 2)
    have hxn_gt : ∀ n, x₀ < xn n := by
      intro n
      dsimp [xn]
      have hpos : 0 < (y - x₀) / ((n : ℝ) + 2) := div_pos (sub_pos.mpr hy_gt) (by positivity)
      linarith
    have hxn_lt : ∀ n, xn n < y := by
      intro n
      dsimp [xn]
      have hpos : (0 : ℝ) < y - x₀ := sub_pos.mpr hy_gt
      have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      linarith [div_lt_self hpos hden]
    have hxn_int : ∀ n, xn n ∈ interior I := by
      intro n
      refine mem_interior.mpr ⟨Set.Ioo x₀ y, ?_, isOpen_Ioo, ⟨hxn_gt n, hxn_lt n⟩⟩
      intro z hz
      exact hI_conv.ordConnected.out hx₀ hy_mem ⟨le_of_lt hz.1, le_of_lt hz.2⟩
    have hxn_mem : ∀ n, xn n ∈ I := fun n => interior_subset (hxn_int n)
    have hxn_tend : Tendsto xn atTop (𝓝 x₀) := by
      dsimp [xn]
      have h0 : Tendsto (fun n : ℕ => (y - x₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.add h0
    have hex : ∀ n, ∃ s : ℝ, ∀ x ∈ I, f (xn n) + s * (x - xn n) ≤ f x :=
      fun n => exists_supporting_slope_of_mem_interior hconv (hxn_int n)
    choose sn hsn using hex
    have hsn_dom : ∀ n, sn n ∈ dualDomain I f := by
      intro n
      refine ⟨sn n * xn n - f (xn n), ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      linarith [hsn n x hx]
    have hle : legendreBiconjugate I f x₀ ≤ f x₀ := by
      refine csSup_le ⟨x₀ * sn 0 - legendreConjugate I f (sn 0), sn 0, hsn_dom 0, rfl⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [fenchel_young_ineq I f hx₀ ht]
    have hge : f x₀ ≤ legendreBiconjugate I f x₀ := by
      have hbdd_bi : BddAbove ((fun t => x₀ * t - legendreConjugate I f t) '' dualDomain I f) := by
        refine ⟨f x₀, ?_⟩
        rintro _ ⟨t, ht, rfl⟩
        linarith [fenchel_young_ineq I f hx₀ ht]
      have hstep : ∀ n, f (xn n) + sn n * (x₀ - xn n) ≤ legendreBiconjugate I f x₀ := by
        intro n
        have hconj_le : legendreConjugate I f (sn n) ≤ sn n * xn n - f (xn n) := by
          refine csSup_le ⟨sn n * xn n - f (xn n), xn n, hxn_mem n, rfl⟩ ?_
          rintro _ ⟨x, hx, rfl⟩
          linarith [hsn n x hx]
        have hbi : x₀ * sn n - legendreConjugate I f (sn n) ≤ legendreBiconjugate I f x₀ :=
          le_csSup hbdd_bi ⟨sn n, hsn_dom n, rfl⟩
        linarith
      have hsn_anti : Antitone sn := by
        intro i j hij
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have hx_lt : xn j < xn i := by
            dsimp [xn]
            have h1 : (0 : ℝ) < y - x₀ := sub_pos.mpr hy_gt
            have h2 : (i : ℝ) + 2 < (j : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hlt 2
            have h3 : (y - x₀) / ((j : ℝ) + 2) < (y - x₀) / ((i : ℝ) + 2) :=
              div_lt_div_of_pos_left h1 (by positivity) h2
            linarith
          have h1 := hsn i (xn j) (hxn_mem j)
          have h2 := hsn j (xn i) (hxn_mem i)
          nlinarith
      by_cases hneg : ∃ N, sn N ≤ 0
      · obtain ⟨N, hN⟩ := hneg
        have hfxn_le : ∀ n ≥ N, f (xn n) ≤ legendreBiconjugate I f x₀ := by
          intro n hn
          have hsn_np : sn n ≤ 0 := le_trans (hsn_anti hn) hN
          have hdx_np : x₀ - xn n ≤ 0 := sub_nonpos.mpr (le_of_lt (hxn_gt n))
          nlinarith [hstep n]
        have hfxn_tend : Tendsto (fun n => f (xn n)) atTop (𝓝 (f x₀)) :=
          (hcont x₀ hx₀).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_tend
              (Eventually.of_forall hxn_mem))
        exact le_of_tendsto hfxn_tend (eventually_atTop.mpr ⟨N, hfxn_le⟩)
      · push Not at hneg
        have hsn_bdd : BddBelow (Set.range sn) := ⟨0, by rintro _ ⟨n, rfl⟩; exact le_of_lt (hneg n)⟩
        let s : ℝ := ⨅ n, sn n
        have hsn_tend : Tendsto sn atTop (𝓝 s) := tendsto_atTop_ciInf hsn_anti hsn_bdd
        have hfxn_tend : Tendsto (fun n => f (xn n)) atTop (𝓝 (f x₀)) :=
          (hcont x₀ hx₀).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxn_tend
              (Eventually.of_forall hxn_mem))
        have hsupp_s : ∀ x ∈ I, f x₀ + s * (x - x₀) ≤ f x := by
          intro x hx
          have hlhs_tend : Tendsto (fun n => f (xn n) + sn n * (x - xn n)) atTop
              (𝓝 (f x₀ + s * (x - x₀))) :=
            hfxn_tend.add (hsn_tend.mul (tendsto_const_nhds.sub hxn_tend))
          exact le_of_tendsto hlhs_tend (Eventually.of_forall (fun n => hsn n x hx))
        exact biconjugate_ge_of_supporting_slope hx₀ hsupp_s
    exact le_antisymm hle hge

/-- **Part 4 (Stationarity Formula):** If `f` is strictly convex and differentiable on an
open convex set `I ⊆ ℝ`, then for every `t ∈ f'(I)` there exists a unique `x₀ ∈ I` with
`f'(x₀) = t`, `t ∈ I^*`, `x₀` is the unique strict global maximizer of `x ↦ t * x - f x`
on `I`, and `f^*(t) = t * x₀ - f x₀`. -/
theorem legendreConjugate_eq_at_stationary
    (I : Set ℝ) (f : ℝ → ℝ)
    (hI_open : IsOpen I)
    (hstrict : StrictConvexOn ℝ I f)
    (hdiff : DifferentiableOn ℝ f I)
    {t : ℝ} (ht : t ∈ deriv f '' I) :
    ∃! x₀ : ℝ, x₀ ∈ I ∧ deriv f x₀ = t ∧
      t ∈ dualDomain I f ∧
      (∀ x ∈ I, x ≠ x₀ → t * x - f x < t * x₀ - f x₀) ∧
      legendreConjugate I f t = t * x₀ - f x₀ := by
  obtain ⟨x₀, hx₀, rfl⟩ := ht
  have hmax_strict : ∀ x ∈ I, x ≠ x₀ →
      deriv f x₀ * x - f x < deriv f x₀ * x₀ - f x₀ := by
    intro x hx hne
    linarith [strict_supporting_tangent hI_open hstrict hdiff hx₀ hx hne]
  have hdom : deriv f x₀ ∈ dualDomain I f := by
    refine ⟨deriv f x₀ * x₀ - f x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_cases hne : x = x₀
    · rw [hne]
    · exact le_of_lt (hmax_strict x hx hne)
  have heq : legendreConjugate I f (deriv f x₀) = deriv f x₀ * x₀ - f x₀ := by
    apply le_antisymm
    · refine csSup_le ⟨deriv f x₀ * x₀ - f x₀, x₀, hx₀, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      by_cases hne : x = x₀
      · rw [hne]
      · exact le_of_lt (hmax_strict x hx hne)
    · exact le_csSup hdom ⟨x₀, hx₀, rfl⟩
  refine ⟨x₀, ⟨hx₀, rfl, hdom, hmax_strict, heq⟩, ?_⟩
  intro x₁ ⟨hx₁, hderiv₁, _, _, _⟩
  by_contra hne
  have h1 : deriv f x₀ * x₁ - f x₁ < deriv f x₀ * x₀ - f x₀ :=
    hmax_strict x₁ hx₁ hne
  have h2 : deriv f x₁ * x₀ - f x₀ < deriv f x₁ * x₁ - f x₁ := by
    linarith [strict_supporting_tangent hI_open hstrict hdiff hx₁ hx₀ (Ne.symm hne)]
  rw [hderiv₁] at h2
  linarith

-- Zone 6: Non-Vacuity Witness
-- Concrete verification on `f(x) = x^2 / 2` over `I = Set.univ`, where `f'(t) = t`
-- and `f^*(t) = t^2 / 2`.
example :
    legendreConjugate Set.univ (fun x : ℝ => x ^ 2 / 2) 3 = (9 : ℝ) / 2 := by
  have hstrict : StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2 / 2) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have hpos : 0 < a * b := mul_pos ha hb
    have hsq : 0 < (x - y) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)
    dsimp only [smul_eq_mul]
    nlinarith
  have hdiff : DifferentiableOn ℝ (fun x : ℝ => x ^ 2 / 2) Set.univ :=
    ((differentiable_pow 2).div_const 2).differentiableOn
  have hderiv : deriv (fun x : ℝ => x ^ 2 / 2) 3 = 3 := by
    have : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * (3 : ℝ) ^ 1) / 2) 3 :=
      (hasDerivAt_pow 2 (3 : ℝ)).div_const 2
    rw [this.deriv]
    norm_num
  have ht : (3 : ℝ) ∈ deriv (fun x : ℝ => x ^ 2 / 2) '' Set.univ :=
    ⟨3, Set.mem_univ 3, hderiv⟩
  obtain ⟨x₀, ⟨_, hx₀_deriv, _, _, heq⟩, _⟩ :=
    legendreConjugate_eq_at_stationary Set.univ (fun x : ℝ => x ^ 2 / 2)
      isOpen_univ hstrict hdiff ht
  have hx₀_eq : x₀ = 3 := by
    have : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * x₀ ^ 1) / 2) x₀ :=
      (hasDerivAt_pow 2 x₀).div_const 2
    rw [this.deriv] at hx₀_deriv
    linarith
  rw [heq, hx₀_eq]
  norm_num

-- Zone 7: Guarded Axiom Footprint Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.legendreConjugate_convexOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms legendreConjugate_convexOn

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.fenchel_young_ineq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fenchel_young_ineq

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.legendreBiconjugate_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms legendreBiconjugate_eq

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.legendreConjugate_eq_at_stationary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms legendreConjugate_eq_at_stationary

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
