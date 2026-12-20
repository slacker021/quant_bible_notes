-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Extrema, Concavity, and Curve Analysis
# Target: First-Derivative Sign-Alternation Criterion
# Markdown Proof: [[Proof of First-Derivative Sign-Alternation Criterion]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976
  (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `x₀ : ℝ`, `δ : ℝ` with `hδ : 0 < δ`, `f : ℝ → ℝ` with
  `hcont : ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ))` and
  `hdiff : DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀})`.
  The left and right punctured components are `Set.Ioo (x₀ - δ) x₀` and
  `Set.Ioo x₀ (x₀ + δ)`. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

open Filter Topology

-- Zone 3: Module-Local Helper Lemma
private lemma deriv_pos_left_implies_lt
    (x₀ δ : ℝ)
    (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}))
    (hpos : ∀ x ∈ Set.Ioo (x₀ - δ) x₀, 0 < deriv f x)
    {x : ℝ} (hx : x ∈ Set.Ioo (x₀ - δ) x₀) :
    f x < f x₀ := by
  have hIcc : Set.Icc x x₀ ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := fun y hy =>
    ⟨lt_of_lt_of_le hx.1 hy.1, lt_of_le_of_lt hy.2 (by linarith [hx.1, hx.2])⟩
  have hIoo : Set.Ioo x x₀ ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} := fun y hy =>
    ⟨hIcc (Set.Ioo_subset_Icc_self hy), ne_of_lt hy.2⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hx.2 (hcont.mono hIcc) (hdiff.mono hIoo)
  have hξ_left : ξ ∈ Set.Ioo (x₀ - δ) x₀ := ⟨lt_trans hx.1 hξ.1, hξ.2⟩
  have hder_pos : 0 < deriv f ξ := hpos ξ hξ_left
  have hdisp_pos : 0 < x₀ - x := sub_pos.mpr hx.2
  rw [hslope, div_pos_iff_of_pos_right hdisp_pos] at hder_pos
  linarith

private lemma deriv_neg_right_implies_lt
    (x₀ δ : ℝ)
    (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}))
    (hneg : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), deriv f x < 0)
    {x : ℝ} (hx : x ∈ Set.Ioo x₀ (x₀ + δ)) :
    f x < f x₀ := by
  have hIcc : Set.Icc x₀ x ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) := fun y hy =>
    ⟨lt_of_lt_of_le (by linarith [hx.1, hx.2]) hy.1, lt_of_le_of_lt hy.2 hx.2⟩
  have hIoo : Set.Ioo x₀ x ⊆ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀} := fun y hy =>
    ⟨hIcc (Set.Ioo_subset_Icc_self hy), ne_of_gt hy.1⟩
  obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope f hx.1 (hcont.mono hIcc) (hdiff.mono hIoo)
  have hξ_right : ξ ∈ Set.Ioo x₀ (x₀ + δ) := ⟨hξ.1, lt_trans hξ.2 hx.2⟩
  have hder_neg : deriv f ξ < 0 := hneg ξ hξ_right
  have hdisp_pos : 0 < x - x₀ := sub_pos.mpr hx.1
  rw [hslope, div_neg_iff] at hder_neg
  rcases hder_neg with ⟨hnum, _⟩ | ⟨_, hden⟩
  · linarith
  · linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Proposition 1 (Strict Local Maximum):
If `f` is continuous on `(x₀ - δ, x₀ + δ)` and differentiable on `(x₀ - δ, x₀ + δ) \ {x₀}`,
with `f'(x) > 0` on `(x₀ - δ, x₀)` and `f'(x) < 0` on `(x₀, x₀ + δ)`, then
`f x < f x₀` for all `x ∈ (x₀ - δ, x₀ + δ) \ {x₀}`.
-/
theorem first_derivative_strict_local_max
    (x₀ δ : ℝ)
    (f : ℝ → ℝ)
    (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}))
    (hleft : ∀ x ∈ Set.Ioo (x₀ - δ) x₀, 0 < deriv f x)
    (hright : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), deriv f x < 0) :
    ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, f x < f x₀ := by
  have _ : 0 < δ := hδ
  intro x hx
  rcases lt_or_gt_of_ne hx.2 with hlt | hgt
  · exact deriv_pos_left_implies_lt x₀ δ f hcont hdiff hleft ⟨hx.1.1, hlt⟩
  · exact deriv_neg_right_implies_lt x₀ δ f hcont hdiff hright ⟨hgt, hx.1.2⟩

/--
Proposition 2 (Strict Local Minimum):
If `f` is continuous on `(x₀ - δ, x₀ + δ)` and differentiable on `(x₀ - δ, x₀ + δ) \ {x₀}`,
with `f'(x) < 0` on `(x₀ - δ, x₀)` and `f'(x) > 0` on `(x₀, x₀ + δ)`, then
`f x > f x₀` for all `x ∈ (x₀ - δ, x₀ + δ) \ {x₀}`.
-/
theorem first_derivative_strict_local_min
    (x₀ δ : ℝ)
    (f : ℝ → ℝ)
    (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}))
    (hleft : ∀ x ∈ Set.Ioo (x₀ - δ) x₀, deriv f x < 0)
    (hright : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), 0 < deriv f x) :
    ∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, f x₀ < f x := by
  have hmax := first_derivative_strict_local_max x₀ δ (-f) hδ hcont.neg hdiff.neg
    (fun x hx => by
      rw [deriv.neg]
      linarith [hleft x hx])
    (fun x hx => by
      rw [deriv.neg]
      linarith [hright x hx])
  intro x hx
  have := hmax x hx
  exact neg_lt_neg_iff.mp this

/--
Proposition 3 (Constant Sign Implies No Local Extremum):
If `f` is continuous on `(x₀ - δ, x₀ + δ)` and differentiable on `(x₀ - δ, x₀ + δ) \ {x₀}`,
and `f'` maintains a constant strict sign on `(x₀ - δ, x₀ + δ) \ {x₀}`, then `x₀` is
neither a local maximum nor a local minimum of `f`.
-/
theorem first_derivative_no_extremum
    (x₀ δ : ℝ)
    (f : ℝ → ℝ)
    (hδ : 0 < δ)
    (hcont : ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ)))
    (hdiff : DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}))
    (hconst :
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, 0 < deriv f x) ∨
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, deriv f x < 0)) :
    ¬ IsLocalMax f x₀ ∧ ¬ IsLocalMin f x₀ := by
  have hpos_case :
      ∀ (g : ℝ → ℝ),
        ContinuousOn g (Set.Ioo (x₀ - δ) (x₀ + δ)) →
        DifferentiableOn ℝ g (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}) →
        (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, 0 < deriv g x) →
        ¬ IsLocalMax g x₀ ∧ ¬ IsLocalMin g x₀ := by
    intro g hg_cont hg_diff hg_pos
    have hlt_left : ∀ x ∈ Set.Ioo (x₀ - δ) x₀, g x < g x₀ := fun x hx =>
      deriv_pos_left_implies_lt x₀ δ g hg_cont hg_diff
        (fun y hy => hg_pos y ⟨⟨hy.1, lt_trans hy.2 (by linarith)⟩, ne_of_lt hy.2⟩) hx
    have hgt_right : ∀ x ∈ Set.Ioo x₀ (x₀ + δ), g x₀ < g x := fun x hx => by
      have := deriv_neg_right_implies_lt x₀ δ (-g) hg_cont.neg hg_diff.neg
        (fun y hy => by
          rw [deriv.neg]
          linarith [hg_pos y ⟨⟨lt_trans (by linarith) hy.1, hy.2⟩, ne_of_gt hy.1⟩]) hx
      exact neg_lt_neg_iff.mp this
    constructor
    · intro hmax
      have hev : ∀ᶠ x in nhds x₀, g x ≤ g x₀ := hmax
      have hright_mem : Set.Ioo x₀ (x₀ + δ) ∈ nhdsWithin x₀ (Set.Ioi x₀) :=
        Ioo_mem_nhdsGT (by linarith)
      have hev_gt : ∀ᶠ x in nhdsWithin x₀ (Set.Ioi x₀), g x ≤ g x₀ :=
        hev.filter_mono nhdsWithin_le_nhds
      have hbot : ∀ᶠ x in nhdsWithin x₀ (Set.Ioi x₀), False :=
        (hev_gt.and hright_mem).mono fun x ⟨hle, hx⟩ => not_lt_of_ge hle (hgt_right x hx)
      exact (nhdsGT_neBot x₀).ne (empty_mem_iff_bot.mp hbot)
    · intro hmin
      have hev : ∀ᶠ x in nhds x₀, g x₀ ≤ g x := hmin
      have hleft_mem : Set.Ioo (x₀ - δ) x₀ ∈ nhdsWithin x₀ (Set.Iio x₀) :=
        Ioo_mem_nhdsLT (by linarith)
      have hev_lt : ∀ᶠ x in nhdsWithin x₀ (Set.Iio x₀), g x₀ ≤ g x :=
        hev.filter_mono nhdsWithin_le_nhds
      have hbot : ∀ᶠ x in nhdsWithin x₀ (Set.Iio x₀), False :=
        (hev_lt.and hleft_mem).mono fun x ⟨hle, hx⟩ => not_lt_of_ge hle (hlt_left x hx)
      exact (nhdsLT_neBot x₀).ne (empty_mem_iff_bot.mp hbot)
  rcases hconst with hpos | hneg
  · exact hpos_case f hcont hdiff hpos
  · have ⟨hmax_neg, hmin_neg⟩ := hpos_case (-f) hcont.neg hdiff.neg
      (fun x hx => by
        rw [deriv.neg]
        linarith [hneg x hx])
    constructor
    · intro hmax
      exact hmin_neg (hmax.neg)
    · intro hmin
      exact hmax_neg (hmin.neg)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `first_derivative_strict_local_max` are jointly
satisfiable by `f(x) = -x²` at `x₀ = 0` with `δ = 1`.
-/
lemma first_derivative_strict_local_max_witness :
    ∃ (x₀ δ : ℝ) (f : ℝ → ℝ),
      0 < δ ∧
      ContinuousOn f (Set.Ioo (x₀ - δ) (x₀ + δ)) ∧
      DifferentiableOn ℝ f (Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) x₀, 0 < deriv f x) ∧
      (∀ x ∈ Set.Ioo x₀ (x₀ + δ), deriv f x < 0) ∧
      (∀ x ∈ Set.Ioo (x₀ - δ) (x₀ + δ) \ {x₀}, f x < f x₀) := by
  let f : ℝ → ℝ := fun x => -(x ^ 2)
  have hderiv : ∀ x : ℝ, deriv f x = -(2 * x) := by
    intro x
    change deriv (-(fun y : ℝ => y ^ 2)) x = -(2 * x)
    rw [deriv.neg, deriv_pow_field]
    simp [mul_comm]
  have hcont : ContinuousOn f (Set.Ioo (0 - 1 : ℝ) (0 + 1)) :=
    (continuous_pow 2).neg.continuousOn
  have hdiff : DifferentiableOn ℝ f (Set.Ioo (0 - 1 : ℝ) (0 + 1) \ {0}) :=
    (differentiable_pow 2).neg.differentiableOn
  have hleft : ∀ x ∈ Set.Ioo (0 - 1 : ℝ) 0, 0 < deriv f x := by
    intro x hx
    rw [hderiv x]
    linarith [hx.2]
  have hright : ∀ x ∈ Set.Ioo (0 : ℝ) (0 + 1), deriv f x < 0 := by
    intro x hx
    rw [hderiv x]
    linarith [hx.1]
  refine ⟨0, 1, f, by norm_num, hcont, hdiff, hleft, hright, ?_⟩
  exact first_derivative_strict_local_max 0 1 f (by norm_num) hcont hdiff hleft hright

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.first_derivative_strict_local_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_derivative_strict_local_max

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.first_derivative_strict_local_min' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_derivative_strict_local_min

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.first_derivative_no_extremum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_derivative_no_extremum

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.first_derivative_strict_local_max_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_derivative_strict_local_max_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
