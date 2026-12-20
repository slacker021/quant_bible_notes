-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Function

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Curve Sketching and Differential Analysis
# Target: Supporting Tangent Characterization of Convexity
# Markdown Proof: [[Proof of Supporting Tangent Characterization of Convexity]]
# Signature Fidelity Note: An open interval $(a, b) \subset \mathbb{R}$ with
  $-\infty \le a < b \le +\infty$ is represented by `s : Set ℝ` with `hs_open : IsOpen s`
  and `hs_conv : Convex ℝ s`. Because `s` is open, `deriv f x` agrees with the
  within-domain derivative `derivWithin f s x` at every `x ∈ s`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

open Filter Topology

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Helper: If `f` is differentiable on an open convex set `s` and convex on `s`, then
every tangent line lies at or below the graph of `f`.
-/
private lemma supporting_tangent_of_convexOn
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hconv : ConvexOn ℝ s f)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ s) (hx : x ∈ s) :
    f x₀ + deriv f x₀ * (x - x₀) ≤ f x := by
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · -- Case x < x₀: take left difference quotients approaching x₀
    have hdiff_at : DifferentiableAt ℝ f x₀ := (hf x₀ hx₀).differentiableAt (hs_open.mem_nhds hx₀)
    have hbound : ∀ᶠ y in 𝓝[<] x₀, (f x₀ - f x) / (x₀ - x) ≤ slope f x₀ y := by
      have hmem : Set.Ioo x x₀ ∈ 𝓝[<] x₀ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Set.Ioi x, isOpen_Ioi.mem_nhds hlt, fun z hz => ⟨hz.1, hz.2⟩⟩
      filter_upwards [hmem] with y hy
      have hpos_x : 0 < x₀ - x := sub_pos.mpr hlt
      have hpos_y : 0 < x₀ - y := sub_pos.mpr hy.2
      let a : ℝ := (x₀ - y) / (x₀ - x)
      let b : ℝ := (y - x) / (x₀ - x)
      have ha : 0 ≤ a := div_nonneg (le_of_lt hpos_y) (le_of_lt hpos_x)
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (le_of_lt hy.1)) (le_of_lt hpos_x)
      have hab : a + b = 1 := by
        dsimp only [a, b]
        field_simp [ne_of_gt hpos_x]
        ring
      have hcomb : a • x + b • x₀ = y := by
        dsimp only [a, b, smul_eq_mul]
        field_simp [ne_of_gt hpos_x]
        ring
      have hineq : f y ≤ a * f x + b * f x₀ := by
        rw [← hcomb]
        simpa [smul_eq_mul] using hconv.2 hx hx₀ ha hb hab
      rw [slope_def_field]
      have hdiv : (f x₀ - f x) / (x₀ - x) ≤ (f y - f x₀) / (y - x₀) := by
        have hneg_y : y - x₀ = -(x₀ - y) := by ring
        rw [hneg_y, div_neg]
        have h1 : (f x₀ - f x) * (x₀ - y) ≤ (f x₀ - f y) * (x₀ - x) := by
          have : f y ≤ ((x₀ - y) * f x + (y - x) * f x₀) / (x₀ - x) := by
            convert hineq using 1
            dsimp only [a, b]
            ring
          have hmul : f y * (x₀ - x) ≤ (x₀ - y) * f x + (y - x) * f x₀ :=
            (le_div_iff₀ hpos_x).mp this
          linarith
        have h2 : (f x₀ - f x) / (x₀ - x) ≤ (f x₀ - f y) / (x₀ - y) := by
          rw [div_le_div_iff₀ hpos_x hpos_y]
          exact h1
        have hneg_eq : (f x₀ - f y) / (x₀ - y) = -((f y - f x₀) / (x₀ - y)) := by ring
        rwa [hneg_eq] at h2
      exact hdiv
    have htend : Tendsto (slope f x₀) (𝓝[<] x₀) (𝓝 (deriv f x₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff_at.hasDerivAt).mono_left
        (nhdsWithin_mono x₀ (fun _ hy => ne_of_lt hy))
    have hle : (f x₀ - f x) / (x₀ - x) ≤ deriv f x₀ := ge_of_tendsto htend hbound
    have hpos : 0 < x₀ - x := sub_pos.mpr hlt
    have hmul : f x₀ - f x ≤ deriv f x₀ * (x₀ - x) := (div_le_iff₀ hpos).mp hle
    linarith
  · -- Case x = x₀
    simp
  · -- Case x > x₀: take right difference quotients approaching x₀
    have hdiff_at : DifferentiableAt ℝ f x₀ := (hf x₀ hx₀).differentiableAt (hs_open.mem_nhds hx₀)
    have hbound : ∀ᶠ y in 𝓝[>] x₀, slope f x₀ y ≤ (f x - f x₀) / (x - x₀) := by
      have hmem : Set.Ioo x₀ x ∈ 𝓝[>] x₀ :=
        mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
          ⟨Set.Iio x, isOpen_Iio.mem_nhds hgt, fun z hz => ⟨hz.2, hz.1⟩⟩
      filter_upwards [hmem] with y hy
      have hpos_x : 0 < x - x₀ := sub_pos.mpr hgt
      have hpos_y : 0 < y - x₀ := sub_pos.mpr hy.1
      let a : ℝ := (x - y) / (x - x₀)
      let b : ℝ := (y - x₀) / (x - x₀)
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr (le_of_lt hy.2)) (le_of_lt hpos_x)
      have hb : 0 ≤ b := div_nonneg (le_of_lt hpos_y) (le_of_lt hpos_x)
      have hab : a + b = 1 := by
        dsimp only [a, b]
        field_simp [ne_of_gt hpos_x]
        ring
      have hcomb : a • x₀ + b • x = y := by
        dsimp only [a, b, smul_eq_mul]
        field_simp [ne_of_gt hpos_x]
        ring
      have hineq : f y ≤ a * f x₀ + b * f x := by
        rw [← hcomb]
        simpa [smul_eq_mul] using hconv.2 hx₀ hx ha hb hab
      rw [slope_def_field, div_le_div_iff₀ hpos_y hpos_x]
      have : f y ≤ ((x - y) * f x₀ + (y - x₀) * f x) / (x - x₀) := by
        convert hineq using 1
        dsimp only [a, b]
        ring
      have hmul : f y * (x - x₀) ≤ (x - y) * f x₀ + (y - x₀) * f x :=
        (le_div_iff₀ hpos_x).mp this
      linarith
    have htend : Tendsto (slope f x₀) (𝓝[>] x₀) (𝓝 (deriv f x₀)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff_at.hasDerivAt).mono_left
        (nhdsWithin_mono x₀ (fun _ hy => ne_of_gt hy))
    have hle : deriv f x₀ ≤ (f x - f x₀) / (x - x₀) := le_of_tendsto htend hbound
    have hpos : 0 < x - x₀ := sub_pos.mpr hgt
    have hmul : deriv f x₀ * (x - x₀) ≤ f x - f x₀ := (le_div_iff₀ hpos).mp hle
    linarith

/--
Supporting Tangent Characterization of Convexity:
If `s ⊆ ℝ` is an open convex set (an open interval `(a, b)` with `-∞ ≤ a < b ≤ +∞`)
and `f : ℝ → ℝ` is differentiable on `s`, then `f` is convex on `s` if and only if
for all `x₀, x ∈ s`, `f x₀ + deriv f x₀ * (x - x₀) ≤ f x`.
-/
theorem supporting_tangent_convex_iff
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) :
    ConvexOn ℝ s f ↔ ∀ x₀ ∈ s, ∀ x ∈ s, f x₀ + deriv f x₀ * (x - x₀) ≤ f x := by
  constructor
  · intro hconv x₀ hx₀ x hx
    exact supporting_tangent_of_convexOn s f hs_open hs_conv hf hconv hx₀ hx
  · intro htan
    refine ⟨hs_conv, ?_⟩
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    let x₀ : ℝ := a • x₁ + b • x₂
    have hx₀ : x₀ ∈ s := hs_conv hx₁ hx₂ ha hb hab
    have h1 : f x₀ + deriv f x₀ * (x₁ - x₀) ≤ f x₁ := htan x₀ hx₀ x₁ hx₁
    have h2 : f x₀ + deriv f x₀ * (x₂ - x₀) ≤ f x₂ := htan x₀ hx₀ x₂ hx₂
    have hm1 : a * (f x₀ + deriv f x₀ * (x₁ - x₀)) ≤ a * f x₁ :=
      mul_le_mul_of_nonneg_left h1 ha
    have hm2 : b * (f x₀ + deriv f x₀ * (x₂ - x₀)) ≤ b * f x₂ :=
      mul_le_mul_of_nonneg_left h2 hb
    have hsum : a * (f x₀ + deriv f x₀ * (x₁ - x₀)) + b * (f x₀ + deriv f x₀ * (x₂ - x₀))
        ≤ a * f x₁ + b * f x₂ := add_le_add hm1 hm2
    have hlhs : a * (f x₀ + deriv f x₀ * (x₁ - x₀)) + b * (f x₀ + deriv f x₀ * (x₂ - x₀)) =
        f x₀ := by
      dsimp only [x₀, smul_eq_mul]
      calc
        a * (f (a * x₁ + b * x₂) + deriv f (a * x₁ + b * x₂) * (x₁ - (a * x₁ + b * x₂))) +
            b * (f (a * x₁ + b * x₂) + deriv f (a * x₁ + b * x₂) * (x₂ - (a * x₁ + b * x₂)))
            = (a + b) * f (a * x₁ + b * x₂) +
              deriv f (a * x₁ + b * x₂) * ((1 - (a + b)) * (a * x₁ + b * x₂)) := by ring
        _ = f (a * x₁ + b * x₂) := by rw [hab]; ring
    rw [hlhs] at hsum
    simpa [smul_eq_mul, x₀] using hsum

/--
Strict Supporting Tangent Characterization of Strict Convexity:
If `s ⊆ ℝ` is an open convex set and `f : ℝ → ℝ` is differentiable on `s`, then
`f` is strictly convex on `s` if and only if for all `x₀, x ∈ s` with `x ≠ x₀`,
`f x₀ + deriv f x₀ * (x - x₀) < f x`.
-/
theorem supporting_tangent_strictConvex_iff
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) :
    StrictConvexOn ℝ s f ↔ ∀ x₀ ∈ s, ∀ x ∈ s, x ≠ x₀ → f x₀ + deriv f x₀ * (x - x₀) < f x := by
  constructor
  · intro hsconv x₀ hx₀ x hx hne
    have hconv : ConvexOn ℝ s f := hsconv.convexOn
    let m : ℝ := (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • x
    have hm : m ∈ s := hs_conv hx₀ hx (by norm_num) (by norm_num) (by norm_num)
    have hmid : f m < (1 / 2 : ℝ) * f x₀ + (1 / 2 : ℝ) * f x := by
      simpa [smul_eq_mul, m] using
        hsconv.2 hx₀ hx hne.symm (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have htan_m : f x₀ + deriv f x₀ * (m - x₀) ≤ f m :=
      supporting_tangent_of_convexOn s f hs_open hs_conv hf hconv hx₀ hm
    have hsub : m - x₀ = (1 / 2 : ℝ) * (x - x₀) := by
      dsimp only [m, smul_eq_mul]
      ring
    rw [hsub] at htan_m
    linarith
  · intro htan
    refine ⟨hs_conv, ?_⟩
    intro x₁ hx₁ x₂ hx₂ hne a b ha hb hab
    let x₀ : ℝ := a • x₁ + b • x₂
    have hx₀ : x₀ ∈ s := hs_conv hx₁ hx₂ (le_of_lt ha) (le_of_lt hb) hab
    have hne1 : x₁ ≠ x₀ := by
      intro heq
      apply hne
      dsimp only [x₀, smul_eq_mul] at heq
      have hb0 : b * (x₁ - x₂) = 0 := by
        have ha1 : a = 1 - b := by linarith
        rw [ha1] at heq
        linarith
      have hx_eq : x₁ - x₂ = 0 := (mul_eq_zero.mp hb0).resolve_left (ne_of_gt hb)
      linarith
    have hne2 : x₂ ≠ x₀ := by
      intro heq
      apply hne
      dsimp only [x₀, smul_eq_mul] at heq
      have ha0 : a * (x₂ - x₁) = 0 := by
        have hb1 : b = 1 - a := by linarith
        rw [hb1] at heq
        linarith
      have hx_eq : x₂ - x₁ = 0 := (mul_eq_zero.mp ha0).resolve_left (ne_of_gt ha)
      linarith
    have h1 : f x₀ + deriv f x₀ * (x₁ - x₀) < f x₁ := htan x₀ hx₀ x₁ hx₁ hne1
    have h2 : f x₀ + deriv f x₀ * (x₂ - x₀) < f x₂ := htan x₀ hx₀ x₂ hx₂ hne2
    have hm1 : a * (f x₀ + deriv f x₀ * (x₁ - x₀)) < a * f x₁ :=
      mul_lt_mul_of_pos_left h1 ha
    have hm2 : b * (f x₀ + deriv f x₀ * (x₂ - x₀)) < b * f x₂ :=
      mul_lt_mul_of_pos_left h2 hb
    have hsum : a * (f x₀ + deriv f x₀ * (x₁ - x₀)) + b * (f x₀ + deriv f x₀ * (x₂ - x₀))
        < a * f x₁ + b * f x₂ := add_lt_add hm1 hm2
    have hlhs : a * (f x₀ + deriv f x₀ * (x₁ - x₀)) + b * (f x₀ + deriv f x₀ * (x₂ - x₀)) = f x₀ := by
      dsimp only [x₀, smul_eq_mul]
      calc
        a * (f (a * x₁ + b * x₂) + deriv f (a * x₁ + b * x₂) * (x₁ - (a * x₁ + b * x₂))) +
            b * (f (a * x₁ + b * x₂) + deriv f (a * x₁ + b * x₂) * (x₂ - (a * x₁ + b * x₂)))
            = (a + b) * f (a * x₁ + b * x₂) +
              deriv f (a * x₁ + b * x₂) * ((1 - (a + b)) * (a * x₁ + b * x₂)) := by ring
        _ = f (a * x₁ + b * x₂) := by rw [hab]; ring
    rw [hlhs] at hsum
    simpa [smul_eq_mul, x₀] using hsum

-- Zone 6: Non-Vacuity Witness (Concrete Instantiation)
/--
Non-vacuity witness: `f(x) = x^2` on `Set.univ` satisfies the strict supporting
tangent characterization and is strictly convex on `ℝ`.
-/
example : StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := by
  have hf : DifferentiableOn ℝ (fun x : ℝ => x ^ 2) Set.univ :=
    (differentiable_pow 2).differentiableOn
  refine (supporting_tangent_strictConvex_iff Set.univ (fun x : ℝ => x ^ 2)
    isOpen_univ convex_univ hf).mpr ?_
  intro x₀ _ x _ hne
  have hderiv : deriv (fun y : ℝ => y ^ 2) x₀ = 2 * x₀ := by
    simp
  rw [hderiv]
  have hsq : 0 < (x - x₀) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  linarith

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.supporting_tangent_convex_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supporting_tangent_convex_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.supporting_tangent_strictConvex_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supporting_tangent_strictConvex_iff

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
