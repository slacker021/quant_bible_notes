-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Curve Sketching and Differential Analysis
# Target: Differential Criteria for Interval Monotonicity (Propositions 1–5)
# Markdown Proof: [[Proof of Differential Criteria for Interval Monotonicity]]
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
Proposition 1 (Strictly Increasing Criterion):
If `s ⊆ ℝ` is an open convex set (an open interval `(a, b)` with `-∞ ≤ a < b ≤ +∞`),
`f : ℝ → ℝ` is differentiable on `s`, and `deriv f x > 0` for all `x ∈ s`,
then `f` is strictly increasing on `s`.
-/
theorem differential_criteria_strictly_increasing
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hderiv : ∀ x ∈ s, 0 < deriv f x) :
    StrictMonoOn f s := by
  intro x hx y hy hlt
  have hIcc : Set.Icc x y ⊆ s := hs_conv.ordConnected.out hx hy
  have hIoo : Set.Ioo x y ⊆ s := Set.Ioo_subset_Icc_self.trans hIcc
  have hcont : ContinuousOn f (Set.Icc x y) := (hf.mono hIcc).continuousOn
  have hdiff_open : DifferentiableOn ℝ f (Set.Ioo x y) := hf.mono hIoo
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff_open
  have hc_s : c ∈ s := hIoo hc
  have _ : IsOpen s := hs_open
  have hc_pos : 0 < deriv f c := hderiv c hc_s
  have hpos : 0 < y - x := sub_pos.mpr hlt
  have hsub_pos : 0 < f y - f x := by
    rw [hslope] at hc_pos
    exact (div_pos_iff.mp hc_pos).resolve_right (fun h => not_lt_of_gt hpos h.2) |>.1
  linarith

/--
Proposition 2 (Non-Decreasing Criterion):
If `s ⊆ ℝ` is an open convex set, `f : ℝ → ℝ` is differentiable on `s`,
then `f` is non-decreasing on `s` if and only if `deriv f x ≥ 0` for all `x ∈ s`.
-/
theorem differential_criteria_nondecreasing
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) :
    MonotoneOn f s ↔ ∀ x ∈ s, 0 ≤ deriv f x := by
  constructor
  · -- Necessity
    intro hmono x hx
    have hdiff_at : DifferentiableAt ℝ f x := (hf x hx).differentiableAt (hs_open.mem_nhds hx)
    have hslope : ∀ᶠ y in 𝓝[>] x, 0 ≤ slope f x y := by
      have hmem : s ∈ 𝓝[>] x := mem_nhdsWithin_of_mem_nhds (hs_open.mem_nhds hx)
      filter_upwards [hmem, self_mem_nhdsWithin] with y hy_s hy_gt
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (hmono hx hy_s (le_of_lt hy_gt)))
        (sub_nonneg.mpr (le_of_lt hy_gt))
    have htend : Tendsto (slope f x) (𝓝[>] x) (𝓝 (deriv f x)) :=
      (hasDerivAt_iff_tendsto_slope.mp hdiff_at.hasDerivAt).mono_left
        (nhdsWithin_mono x (fun _ hy => ne_of_gt hy))
    exact ge_of_tendsto htend hslope
  · -- Sufficiency
    intro hderiv x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_refl _
    · have hIcc : Set.Icc x y ⊆ s := hs_conv.ordConnected.out hx hy
      have hIoo : Set.Ioo x y ⊆ s := Set.Ioo_subset_Icc_self.trans hIcc
      have hcont : ContinuousOn f (Set.Icc x y) := (hf.mono hIcc).continuousOn
      have hdiff_open : DifferentiableOn ℝ f (Set.Ioo x y) := hf.mono hIoo
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff_open
      have hc_nonneg : 0 ≤ deriv f c := hderiv c (hIoo hc)
      have hpos : 0 < y - x := sub_pos.mpr hlt
      have hsub_nonneg : 0 ≤ f y - f x := by
        rw [hslope] at hc_nonneg
        exact (div_nonneg_iff.mp hc_nonneg).resolve_right (fun h => not_le_of_gt hpos h.2) |>.1
      linarith

/--
Proposition 3 (Constant Function Criterion):
If `s ⊆ ℝ` is an open convex set, `f : ℝ → ℝ` is differentiable on `s`,
then `f` is constant on `s` if and only if `deriv f x = 0` for all `x ∈ s`.
-/
theorem differential_criteria_constant
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) :
    (∀ x ∈ s, ∀ y ∈ s, f x = f y) ↔ ∀ x ∈ s, deriv f x = 0 := by
  constructor
  · intro hconst x hx
    have hmem : s ∈ 𝓝 x := hs_open.mem_nhds hx
    have heq : f =ᶠ[𝓝 x] fun _ => f x :=
      Filter.eventually_of_mem hmem (fun y hy => hconst y hy x hx)
    rw [heq.deriv_eq, deriv_const]
  · intro hderiv x hx y hy
    have hmono : MonotoneOn f s :=
      (differential_criteria_nondecreasing s f hs_open hs_conv hf).mpr
        (fun z hz => le_of_eq (hderiv z hz).symm)
    have hanti : MonotoneOn (-f) s :=
      (differential_criteria_nondecreasing s (-f) hs_open hs_conv hf.neg).mpr
        (fun z hz => by
          rw [deriv.neg, hderiv z hz]
          simp)
    rcases le_total x y with hxy | hyx
    · exact le_antisymm (hmono hx hy hxy) (neg_le_neg_iff.mp (hanti hx hy hxy))
    · exact le_antisymm (neg_le_neg_iff.mp (hanti hy hx hyx)) (hmono hy hx hyx)

/--
Proposition 4 (Non-Increasing Criterion):
If `s ⊆ ℝ` is an open convex set, `f : ℝ → ℝ` is differentiable on `s`,
then `f` is non-increasing on `s` if and only if `deriv f x ≤ 0` for all `x ∈ s`.
-/
theorem differential_criteria_nonincreasing
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) :
    AntitoneOn f s ↔ ∀ x ∈ s, deriv f x ≤ 0 := by
  have hiff := differential_criteria_nondecreasing s (-f) hs_open hs_conv hf.neg
  have hmono : AntitoneOn f s ↔ MonotoneOn (-f) s := by
    constructor <;> intro h x hx y hy hxy
    · exact neg_le_neg (h hx hy hxy)
    · exact neg_le_neg_iff.mp (h hx hy hxy)
  rw [hmono, hiff]
  constructor
  · intro h x hx
    have hneg := h x hx
    rw [deriv.neg] at hneg
    linarith
  · intro h x hx
    rw [deriv.neg]
    linarith [h x hx]

/--
Proposition 5 (Strictly Decreasing Criterion):
If `s ⊆ ℝ` is an open convex set, `f : ℝ → ℝ` is differentiable on `s`,
and `deriv f x < 0` for all `x ∈ s`, then `f` is strictly decreasing on `s`.
-/
theorem differential_criteria_strictly_decreasing
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hderiv : ∀ x ∈ s, deriv f x < 0) :
    StrictAntiOn f s := by
  have hsm := differential_criteria_strictly_increasing s (-f) hs_open hs_conv hf.neg
    (fun x hx => by
      rw [deriv.neg]
      linarith [hderiv x hx])
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (hsm hx hy hxy)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `differential_criteria_strictly_increasing` are jointly
satisfiable by a non-constant differentiable function on an open convex interval.
-/
lemma differential_criteria_witness :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      IsOpen s ∧
      Convex ℝ s ∧
      DifferentiableOn ℝ f s ∧
      (∀ x ∈ s, 0 < deriv f x) ∧
      (∃ x₁ ∈ s, ∃ x₂ ∈ s, x₁ < x₂ ∧ f x₁ < f x₂) := by
  refine ⟨Set.Ioo (0 : ℝ) 2, fun x => x, isOpen_Ioo, convex_Ioo 0 2, differentiableOn_id, ?_,
    ⟨0.5, by norm_num, 1.5, by norm_num, by norm_num, by norm_num⟩⟩
  intro x _
  rw [deriv_id'']
  norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.differential_criteria_strictly_increasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differential_criteria_strictly_increasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.differential_criteria_nondecreasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differential_criteria_nondecreasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.differential_criteria_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differential_criteria_constant

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.differential_criteria_nonincreasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differential_criteria_nonincreasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.differential_criteria_strictly_decreasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differential_criteria_strictly_decreasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.differential_criteria_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differential_criteria_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
