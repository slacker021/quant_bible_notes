-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Curve Sketching and Differential Analysis
# Target: Necessary Condition for an Inflection Point
# Markdown Proof: [[Proof of Necessary Condition for an Inflection Point]]
# Signature Fidelity Note: An inflection point `c : ℝ` of `f : ℝ → ℝ` is represented
  by the existence of `δ > 0` such that `f` is convex on `[c - δ, c]` and concave on
  `[c, c + δ]`, or vice versa (`ConcaveOn` on `[c - δ, c]` and `ConvexOn` on `[c, c + δ]`).
  Together with differentiability of `f` on `(c - δ, c + δ)` and differentiability of
  `deriv f` at `c`, this yields `deriv (deriv f) c = 0` via Fermat's theorem.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

open Filter Topology

-- Zone 3: Supporting Definitions
/--
A point `c : ℝ` is a (convexity-switching) inflection point of `f : ℝ → ℝ` if there exists
`δ > 0` such that `f` switches between convexity and concavity at `c`: either `f` is convex
on `[c - δ, c]` and concave on `[c, c + δ]`, or concave on `[c - δ, c]` and convex on
`[c, c + δ]`.
-/
def IsInflectionPoint (f : ℝ → ℝ) (c : ℝ) : Prop :=
  ∃ δ > 0,
    (ConvexOn ℝ (Set.Icc (c - δ) c) f ∧ ConcaveOn ℝ (Set.Icc c (c + δ)) f) ∨
    (ConcaveOn ℝ (Set.Icc (c - δ) c) f ∧ ConvexOn ℝ (Set.Icc c (c + δ)) f)

-- Zone 4: Helper Lemmas
private lemma deriv_le_of_convexOn_left
    {f : ℝ → ℝ} {c δ x : ℝ}
    (hconv : ConvexOn ℝ (Set.Icc (c - δ) c) f)
    (hx_mem : x ∈ Set.Ioo (c - δ) c)
    (hdiff_x : DifferentiableAt ℝ f x)
    (hdiff_c : DifferentiableAt ℝ f c) :
    deriv f x ≤ deriv f c := by
  have hx_lt : x < c := hx_mem.2
  have hx_Icc : x ∈ Set.Icc (c - δ) c := ⟨le_of_lt hx_mem.1, le_of_lt hx_lt⟩
  have hc_Icc : c ∈ Set.Icc (c - δ) c := ⟨by linarith [hx_mem.1, hx_lt], le_refl c⟩
  have h1 : deriv f x ≤ slope f x c := hconv.deriv_le_slope hx_Icc hc_Icc hx_lt hdiff_x
  have h2 : slope f x c ≤ deriv f c := by
    have htend : Tendsto (slope f c) (𝓝[<] c) (𝓝 (deriv f c)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff_c.hasDerivAt).mono_left
        (nhdsWithin_mono c (fun _ hy => ne_of_lt hy))
    have hle : ∀ᶠ y in 𝓝[<] c, slope f x c ≤ slope f c y := by
      have hmem : Set.Ioo x c ∈ 𝓝[<] c := Ioo_mem_nhdsLT hx_lt
      filter_upwards [hmem] with y hy
      have hy_Icc : y ∈ Set.Icc (c - δ) c := ⟨by linarith [hx_mem.1, hy.1], le_of_lt hy.2⟩
      have h1' : (f y - f x) / (y - x) ≤ (f c - f y) / (c - y) :=
        hconv.slope_mono_adjacent hx_Icc hc_Icc hy.1 hy.2
      have h2' : slope f x c ≤ slope f y c := by
        rw [slope_def_field, slope_def_field]
        have hpos_yx : 0 < y - x := sub_pos.mpr hy.1
        have hpos_cy : 0 < c - y := sub_pos.mpr hy.2
        have hpos_cx : 0 < c - x := sub_pos.mpr hx_lt
        rw [div_le_div_iff₀ hpos_cx hpos_cy]
        rw [div_le_div_iff₀ hpos_yx hpos_cy] at h1'
        nlinarith
      rwa [slope_comm f y c] at h2'
    exact ge_of_tendsto htend hle
  exact h1.trans h2

private lemma deriv_le_of_concaveOn_right
    {f : ℝ → ℝ} {c δ x : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc c (c + δ)) f)
    (hx_mem : x ∈ Set.Ioo c (c + δ))
    (hdiff_x : DifferentiableAt ℝ f x)
    (hdiff_c : DifferentiableAt ℝ f c) :
    deriv f x ≤ deriv f c := by
  have hconv : ConvexOn ℝ (Set.Icc c (c + δ)) (-f) := hconc.neg
  have hx_gt : c < x := hx_mem.1
  have hx_Icc : x ∈ Set.Icc c (c + δ) := ⟨le_of_lt hx_gt, le_of_lt hx_mem.2⟩
  have hc_Icc : c ∈ Set.Icc c (c + δ) := ⟨le_refl c, by linarith [hx_gt, hx_mem.2]⟩
  have h1 : slope (-f) c x ≤ deriv (-f) x := hconv.slope_le_deriv hc_Icc hx_Icc hx_gt hdiff_x.neg
  have h2 : deriv (-f) c ≤ slope (-f) c x := by
    have htend : Tendsto (slope (-f) c) (𝓝[>] c) (𝓝 (deriv (-f) c)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff_c.neg.hasDerivAt).mono_left
        (nhdsWithin_mono c (fun _ hy => ne_of_gt hy))
    have hle : ∀ᶠ y in 𝓝[>] c, slope (-f) c y ≤ slope (-f) c x := by
      have hmem : Set.Ioo c x ∈ 𝓝[>] c := Ioo_mem_nhdsGT hx_gt
      filter_upwards [hmem] with y hy
      have h1' : ((-f) y - (-f) c) / (y - c) ≤ ((-f) x - (-f) y) / (x - y) :=
        hconv.slope_mono_adjacent hc_Icc hx_Icc hy.1 hy.2
      rw [slope_def_field, slope_def_field]
      have hpos_yc : 0 < y - c := sub_pos.mpr hy.1
      have hpos_xy : 0 < x - y := sub_pos.mpr hy.2
      have hpos_xc : 0 < x - c := sub_pos.mpr hx_gt
      rw [div_le_div_iff₀ hpos_yc hpos_xc]
      rw [div_le_div_iff₀ hpos_yc hpos_xy] at h1'
      nlinarith
    exact le_of_tendsto htend hle
  have hcomb : deriv (-f) c ≤ deriv (-f) x := h2.trans h1
  simpa [deriv.neg] using hcomb

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Necessary Condition for an Inflection Point:
If `f : ℝ → ℝ` is differentiable on a neighborhood of `c`, `deriv f` is differentiable at `c`,
and `c` is an inflection point of `f` (switching between convexity and concavity at `c`),
then `deriv (deriv f) c = 0`.
-/
theorem necessary_condition_inflection_point
    (f : ℝ → ℝ)
    (c : ℝ)
    (hdiff : ∀ᶠ x in 𝓝 c, DifferentiableAt ℝ f x)
    (hdiff2 : DifferentiableAt ℝ (deriv f) c)
    (hinf : IsInflectionPoint f c) :
    deriv (deriv f) c = 0 := by
  obtain ⟨δ, hδ_pos, hswitch⟩ := hinf
  have hdiff_c : DifferentiableAt ℝ f c := hdiff.self_of_nhds
  rcases hswitch with ⟨hconv_L, hconc_R⟩ | ⟨hconc_L, hconv_R⟩
  · -- Convex on left, concave on right => local maximum of `deriv f` at `c`
    have hmax : IsLocalMax (deriv f) c := by
      have hmem : Set.Ioo (c - δ) (c + δ) ∈ 𝓝 c :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      filter_upwards [hmem, hdiff] with x hx hdiff_x
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · exact deriv_le_of_convexOn_left hconv_L ⟨hx.1, hlt⟩ hdiff_x hdiff_c
      · exact le_refl _
      · exact deriv_le_of_concaveOn_right hconc_R ⟨hgt, hx.2⟩ hdiff_x hdiff_c
    exact hmax.deriv_eq_zero
  · -- Concave on left, convex on right => local minimum of `deriv f` at `c`
    have hmin : IsLocalMin (deriv f) c := by
      have hconv_L : ConvexOn ℝ (Set.Icc (c - δ) c) (-f) := hconc_L.neg
      have hconc_R : ConcaveOn ℝ (Set.Icc c (c + δ)) (-f) := hconv_R.neg
      have hdiff_c' : DifferentiableAt ℝ (-f) c := hdiff_c.neg
      have hmem : Set.Ioo (c - δ) (c + δ) ∈ 𝓝 c :=
        isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
      filter_upwards [hmem, hdiff] with x hx hdiff_x
      rcases lt_trichotomy x c with hlt | rfl | hgt
      · have hle := deriv_le_of_convexOn_left hconv_L ⟨hx.1, hlt⟩ hdiff_x.neg hdiff_c'
        simpa [deriv.neg] using hle
      · exact le_refl _
      · have hle := deriv_le_of_concaveOn_right hconc_R ⟨hgt, hx.2⟩ hdiff_x.neg hdiff_c'
        simpa [deriv.neg] using hle
    exact hmin.deriv_eq_zero

-- Zone 6: Non-Vacuity Witness
/--
Non-vacuity witness: `f(x) = x^3` at `c = 0` is twice differentiable, switches from concave
on `[-1, 0]` to convex on `[0, 1]`, and satisfies `deriv (deriv f) 0 = 0`.
-/
example :
    ∃ (f : ℝ → ℝ) (c : ℝ),
      (∀ᶠ x in 𝓝 c, DifferentiableAt ℝ f x) ∧
      DifferentiableAt ℝ (deriv f) c ∧
      IsInflectionPoint f c ∧
      deriv (deriv f) c = 0 := by
  refine ⟨fun x => x ^ 3, 0, ?_, ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall (fun x => differentiableAt_pow 3)
  · have hd : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := by
      ext x; simp
    rw [hd]
    exact (differentiableAt_pow 2).const_mul 3
  · refine ⟨1, by norm_num, Or.inr ⟨?_, ?_⟩⟩
    · norm_num
      exact concaveOn_of_deriv2_nonpos (convex_Icc (-1) 0)
        (continuous_pow 3).continuousOn
        (fun x _ => (differentiableAt_pow 3).differentiableWithinAt)
        (fun x _ => by
          have hd : deriv (fun y : ℝ => y ^ 3) = fun y => 3 * y ^ 2 := by
            ext y; simp
          rw [hd]
          exact ((differentiableAt_pow 2).const_mul 3).differentiableWithinAt)
        (fun x hx => by
          have hd : deriv (fun y : ℝ => y ^ 3) = fun y => 3 * y ^ 2 := by
            ext y; simp
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd]
          have hd2 : deriv (fun y : ℝ => 3 * y ^ 2) x = 6 * x := by
            simp; ring
          rw [hd2]
          linarith [(interior_subset hx).2])
    · norm_num
      exact convexOn_of_deriv2_nonneg (convex_Icc 0 1)
        (continuous_pow 3).continuousOn
        (fun x _ => (differentiableAt_pow 3).differentiableWithinAt)
        (fun x _ => by
          have hd : deriv (fun y : ℝ => y ^ 3) = fun y => 3 * y ^ 2 := by
            ext y; simp
          rw [hd]
          exact ((differentiableAt_pow 2).const_mul 3).differentiableWithinAt)
        (fun x hx => by
          have hd : deriv (fun y : ℝ => y ^ 3) = fun y => 3 * y ^ 2 := by
            ext y; simp
          simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq, hd]
          have hd2 : deriv (fun y : ℝ => 3 * y ^ 2) x = 6 * x := by
            simp; ring
          rw [hd2]
          linarith [(interior_subset hx).1])
  · have hd : deriv (fun x : ℝ => x ^ 3) = fun x => 3 * x ^ 2 := by
      ext x; simp
    rw [hd]
    simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.necessary_condition_inflection_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms necessary_condition_inflection_point

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
