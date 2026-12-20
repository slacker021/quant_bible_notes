-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Convex.Slope
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Curve Sketching and Differential Analysis
# Target: Asymptotic Rigidity and Boundedness of Convex Functions (Parts 1–3)
# Markdown Proof: [[Proof of Asymptotic Rigidity and Boundedness of Convex Functions]]
# Signature Fidelity Note: Convexity on `ℝ` is represented by `ConvexOn ℝ Set.univ f`,
  and convexity on `(a, +∞)` by `ConvexOn ℝ (Set.Ioi a) f`. Limits at `+∞` and `-∞`
  use Mathlib's `Filter.Tendsto`, `Filter.atTop`, `Filter.atBot`, and `nhds`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open Filter Topology

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 3: Supporting Helper Lemmas
private lemma tendsto_slope_from_div_atTop
    (f : ℝ → ℝ) (y : ℝ)
    (h : Tendsto (fun z : ℝ => f z / z) atTop (𝓝 0)) :
    Tendsto (fun z : ℝ => (f z - f y) / (z - y)) atTop (𝓝 0) := by
  have h_inv : Tendsto (fun z : ℝ => z⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h_fy : Tendsto (fun z : ℝ => f y / z) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h_inv.const_mul (f y)
  have h_num : Tendsto (fun z : ℝ => f z / z - f y / z) atTop (𝓝 (0 - 0)) :=
    h.sub h_fy
  have h_den : Tendsto (fun z : ℝ => 1 - y / z) atTop (𝓝 (1 - 0)) := by
    have hy : Tendsto (fun z : ℝ => y / z) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using h_inv.const_mul y
    exact tendsto_const_nhds.sub hy
  have h_quot :
      Tendsto (fun z : ℝ => (f z / z - f y / z) / (1 - y / z)) atTop
        (𝓝 ((0 - 0) / (1 - 0))) :=
    h_num.div h_den (by norm_num)
  have h_eq :
      (fun z : ℝ => (f z - f y) / (z - y)) =ᶠ[atTop]
        (fun z : ℝ => (f z / z - f y / z) / (1 - y / z)) := by
    filter_upwards [eventually_gt_atTop (max 0 y)] with z hz
    have hz0 : z ≠ 0 := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hz)
    have hzy : z - y ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hz))
    have hden : 1 - y / z ≠ 0 := by
      intro heq
      have : z - y = 0 := by
        have := congrArg (· * z) heq
        field_simp [hz0] at this
        linarith
      exact hzy this
    field_simp [hz0, hzy, hden]
  simpa using h_quot.congr' h_eq.symm

private lemma tendsto_slope_from_div_atBot
    (f : ℝ → ℝ) (x : ℝ)
    (h : Tendsto (fun w : ℝ => f w / w) atBot (𝓝 0)) :
    Tendsto (fun w : ℝ => (f w - f x) / (w - x)) atBot (𝓝 0) := by
  have h_inv : Tendsto (fun w : ℝ => w⁻¹) atBot (𝓝 0) := tendsto_inv_atBot_zero
  have h_fx : Tendsto (fun w : ℝ => f x / w) atBot (𝓝 0) := by
    simpa [div_eq_mul_inv] using h_inv.const_mul (f x)
  have h_num : Tendsto (fun w : ℝ => f w / w - f x / w) atBot (𝓝 (0 - 0)) :=
    h.sub h_fx
  have h_den : Tendsto (fun w : ℝ => 1 - x / w) atBot (𝓝 (1 - 0)) := by
    have hx : Tendsto (fun w : ℝ => x / w) atBot (𝓝 0) := by
      simpa [div_eq_mul_inv] using h_inv.const_mul x
    exact tendsto_const_nhds.sub hx
  have h_quot :
      Tendsto (fun w : ℝ => (f w / w - f x / w) / (1 - x / w)) atBot
        (𝓝 ((0 - 0) / (1 - 0))) :=
    h_num.div h_den (by norm_num)
  have h_eq :
      (fun w : ℝ => (f w - f x) / (w - x)) =ᶠ[atBot]
        (fun w : ℝ => (f w / w - f x / w) / (1 - x / w)) := by
    filter_upwards [eventually_lt_atBot (min 0 x)] with w hw
    have hw0 : w ≠ 0 := ne_of_lt (lt_of_lt_of_le hw (min_le_left _ _))
    have hwx : w - x ≠ 0 := sub_ne_zero.mpr (ne_of_lt (lt_of_lt_of_le hw (min_le_right _ _)))
    have hden : 1 - x / w ≠ 0 := by
      intro heq
      have : w - x = 0 := by
        have := congrArg (· * w) heq
        field_simp [hw0] at this
        linarith
      exact hwx this
    field_simp [hw0, hwx, hden]
  simpa using h_quot.congr' h_eq.symm

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Part 1 (Bounded-Above Convex Function on `ℝ` is Constant):
If `f : ℝ → ℝ` is convex on `ℝ` and bounded from above, then `f` is constant.
-/
theorem convex_bddAbove_is_const
    (f : ℝ → ℝ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hbdd : BddAbove (Set.range f)) :
    ∀ x y : ℝ, f x = f y := by
  obtain ⟨M, hM⟩ := hbdd
  have hle : ∀ x y : ℝ, f y ≤ f x := by
    intro x y
    by_contra hlt
    push Not at hlt
    set δ := f y - f x with hδ_def
    have hδ_pos : 0 < δ := sub_pos.mpr hlt
    have hMx : 0 ≤ M - f x := by
      have : f x ≤ M := hM ⟨x, rfl⟩
      linarith
    set t : ℝ := max 1 ((M - f x) / δ) with ht_def
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ht_ge : (M - f x) / δ ≤ t := le_max_right _ _
    have h1t_pos : 0 < 1 + t := by linarith
    set z : ℝ := y + t * (y - x) with hz_def
    have ha_nn : 0 ≤ t / (1 + t) := div_nonneg (le_of_lt ht_pos) (le_of_lt h1t_pos)
    have hb_nn : 0 ≤ 1 / (1 + t) := div_nonneg zero_le_one (le_of_lt h1t_pos)
    have hab : t / (1 + t) + 1 / (1 + t) = 1 := by
      field_simp [ne_of_gt h1t_pos]
      ring
    have hcomb : (t / (1 + t)) • x + (1 / (1 + t)) • z = y := by
      simp only [smul_eq_mul, hz_def]
      field_simp [ne_of_gt h1t_pos]
      ring
    have hineq : f y ≤ (t / (1 + t)) * f x + (1 / (1 + t)) * f z := by
      have := hconv.2 (Set.mem_univ x) (Set.mem_univ z) ha_nn hb_nn hab
      rw [hcomb] at this
      simpa [smul_eq_mul] using this
    have hfz : f z ≤ M := hM ⟨z, rfl⟩
    have hineq2 : f y ≤ (t / (1 + t)) * f x + (1 / (1 + t)) * M := by
      have hmul : (1 / (1 + t)) * f z ≤ (1 / (1 + t)) * M :=
        mul_le_mul_of_nonneg_left hfz hb_nn
      linarith
    have hdiff : f y - f x ≤ (M - f x) / (1 + t) := by
      have : (t / (1 + t)) * f x + (1 / (1 + t)) * M - f x = (M - f x) / (1 + t) := by
        field_simp [ne_of_gt h1t_pos]
        ring
      linarith
    have hM_lt : M - f x < δ * (1 + t) := by
      have : M - f x ≤ t * δ := (div_le_iff₀ hδ_pos).mp ht_ge
      linarith
    have hfrac_lt : (M - f x) / (1 + t) < δ := (div_lt_iff₀ h1t_pos).mpr hM_lt
    linarith
  intro x y
  exact le_antisymm (hle y x) (hle x y)

/--
Part 2 (Sublinear Convex Function on `ℝ` is Constant):
If `f : ℝ → ℝ` is convex on `ℝ` and `f(x)/x → 0` as `x → ±∞`, then `f` is constant.
-/
theorem convex_sublinear_is_const
    (f : ℝ → ℝ)
    (hconv : ConvexOn ℝ Set.univ f)
    (hTop : Tendsto (fun x : ℝ => f x / x) atTop (𝓝 0))
    (hBot : Tendsto (fun x : ℝ => f x / x) atBot (𝓝 0)) :
    ∀ x y : ℝ, f x = f y := by
  have hle : ∀ x y : ℝ, x < y → f y ≤ f x := by
    intro x y hxy
    have hslope_bound : ∀ z : ℝ, y < z → (f y - f x) / (y - x) ≤ (f z - f y) / (z - y) := by
      intro z hyz
      exact hconv.slope_mono_adjacent (Set.mem_univ x) (Set.mem_univ z) hxy hyz
    have ht : Tendsto (fun z : ℝ => (f z - f y) / (z - y)) atTop (𝓝 0) :=
      tendsto_slope_from_div_atTop f y hTop
    have h0 : (f y - f x) / (y - x) ≤ 0 :=
      ge_of_tendsto ht (eventually_gt_atTop y |>.mono hslope_bound)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have : f y - f x ≤ 0 := (div_nonpos_iff.mp h0).elim
      (fun h => absurd h.2 (not_le_of_gt hpos)) (fun h => h.1)
    linarith
  have hge : ∀ x y : ℝ, x < y → f x ≤ f y := by
    intro x y hxy
    have hslope_bound : ∀ w : ℝ, w < x → (f x - f w) / (x - w) ≤ (f y - f x) / (y - x) := by
      intro w hwx
      exact hconv.slope_mono_adjacent (Set.mem_univ w) (Set.mem_univ y) hwx hxy
    have ht : Tendsto (fun w : ℝ => (f w - f x) / (w - x)) atBot (𝓝 0) :=
      tendsto_slope_from_div_atBot f x hBot
    have heq : ∀ w : ℝ, (f x - f w) / (x - w) = (f w - f x) / (w - x) := by
      intro w
      rw [← neg_div_neg_eq]
      congr 1 <;> ring
    have h0 : 0 ≤ (f y - f x) / (y - x) :=
      le_of_tendsto ht
        (eventually_lt_atBot x |>.mono fun w hw => by rw [← heq]; exact hslope_bound w hw)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have : 0 ≤ f y - f x := (div_nonneg_iff.mp h0).elim
      (fun h => h.1) (fun h => absurd h.2 (not_le_of_gt hpos))
    linarith
  intro x y
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact le_antisymm (hge x y hxy) (hle x y hxy)
  · rfl
  · exact le_antisymm (hle y x hyx) (hge y x hyx)

/--
Part 3 (Asymptotic Slope Limit of Convex Functions on `(a, +∞)`):
If `f : ℝ → ℝ` is convex on `(a, +∞)`, then `f(x)/x` either converges to a finite limit
`L : ℝ` as `x → +∞` or diverges to `+∞`.
-/
theorem convex_on_Ioi_asymptotic_slope
    (a : ℝ)
    (f : ℝ → ℝ)
    (hconv : ConvexOn ℝ (Set.Ioi a) f) :
    (∃ L : ℝ, Tendsto (fun x : ℝ => f x / x) atTop (𝓝 L)) ∨
      Tendsto (fun x : ℝ => f x / x) atTop atTop := by
  set x₀ : ℝ := a + 1 with hx₀_def
  have hx₀ : x₀ ∈ Set.Ioi a := by simp [hx₀_def]
  set g : ℝ → ℝ := fun x => (f x - f x₀) / (x - x₀) with hg_def
  have hmono : MonotoneOn g (Set.Ioi x₀) := by
    intro x hx y hy hxy
    have hxy_lt_or_eq := eq_or_lt_of_le hxy
    rcases hxy_lt_or_eq with rfl | hlt
    · exact le_rfl
    · have hslope := hconv.slope_mono_adjacent hx₀
        (Set.Ioi_subset_Ioi (by linarith : a ≤ x₀) hy) hx hlt
      exact le_trans (by
        have hxpos : 0 < x - x₀ := sub_pos.mpr hx
        have hypos : 0 < y - x := sub_pos.mpr hlt
        have hyx₀pos : 0 < y - x₀ := by linarith
        have h1 : (f x - f x₀) * (y - x) ≤ (f y - f x) * (x - x₀) := by
          have := (div_le_div_iff₀ hxpos hypos).mp hslope
          exact this
        simp only [hg_def]
        rw [div_le_div_iff₀ hxpos hyx₀pos]
        nlinarith) le_rfl
  have h_inv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h_one_sub : Tendsto (fun x : ℝ => 1 - x₀ / x) atTop (𝓝 1) := by
    have : Tendsto (fun x : ℝ => x₀ / x) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using h_inv.const_mul x₀
    simpa using tendsto_const_nhds.sub this
  have h_fx₀ : Tendsto (fun x : ℝ => f x₀ / x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using h_inv.const_mul (f x₀)
  have h_eq :
      (fun x : ℝ => f x / x) =ᶠ[atTop]
        (fun x : ℝ => g x * (1 - x₀ / x) + f x₀ / x) := by
    filter_upwards [eventually_gt_atTop (max 0 x₀)] with x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hx)
    have hxx₀ : x - x₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hx))
    simp only [hg_def]
    field_simp [hx0, hxx₀]
    ring
  by_cases hbdd : BddAbove (g '' Set.Ioi x₀)
  · left
    set L : ℝ := sSup (g '' Set.Ioi x₀) with hL_def
    refine ⟨L, ?_⟩
    have hg_tendsto : Tendsto g atTop (𝓝 L) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hne : (g '' Set.Ioi x₀).Nonempty := ⟨g (x₀ + 1), x₀ + 1, by simp, rfl⟩
      have hlt : L - ε < sSup (g '' Set.Ioi x₀) := by linarith
      obtain ⟨y, ⟨x₁, hx₁, rfl⟩, hy⟩ := exists_lt_of_lt_csSup hne hlt
      refine ⟨x₁, fun x hx => ?_⟩
      have hx_mem : x ∈ Set.Ioi x₀ := lt_of_lt_of_le hx₁ hx
      have hgx_le : g x ≤ L := le_csSup hbdd ⟨x, hx_mem, rfl⟩
      have hgx_ge : g x₁ ≤ g x := hmono hx₁ hx_mem hx
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    have h_rhs : Tendsto (fun x : ℝ => g x * (1 - x₀ / x) + f x₀ / x) atTop (𝓝 (L * 1 + 0)) :=
      (hg_tendsto.mul h_one_sub).add h_fx₀
    simpa using h_rhs.congr' h_eq.symm
  · right
    have hg_top : Tendsto g atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      have hnot : ¬ ∀ y ∈ g '' Set.Ioi x₀, y ≤ M := fun h => hbdd ⟨M, h⟩
      push Not at hnot
      obtain ⟨y, ⟨x₁, hx₁, rfl⟩, hy⟩ := hnot
      exact ⟨x₁, fun x hx => le_trans (le_of_lt hy) (hmono hx₁ (lt_of_lt_of_le hx₁ hx) hx)⟩
    have h_prod : Tendsto (fun x : ℝ => g x * (1 - x₀ / x)) atTop atTop :=
      hg_top.atTop_mul_pos zero_lt_one h_one_sub
    have h_rhs : Tendsto (fun x : ℝ => g x * (1 - x₀ / x) + f x₀ / x) atTop atTop :=
      h_prod.atTop_add h_fx₀
    exact h_rhs.congr' h_eq.symm

-- Zone 6: Non-Vacuity Witness
/-- Witness: the constant zero function satisfies Part 1. -/
theorem witness_const_zero_part1 :
    ∀ x y : ℝ, (fun _ : ℝ => (0 : ℝ)) x = (fun _ : ℝ => (0 : ℝ)) y :=
  convex_bddAbove_is_const (fun _ => 0) (convexOn_const 0 convex_univ)
    ⟨0, by rintro _ ⟨_, rfl⟩; rfl⟩

/-- Witness: the identity function satisfies Part 3 with finite limit `1`. -/
theorem witness_id_part3 :
    (∃ L : ℝ, Tendsto (fun x : ℝ => (fun t : ℝ => t) x / x) atTop (𝓝 L)) ∨
      Tendsto (fun x : ℝ => (fun t : ℝ => t) x / x) atTop atTop :=
  convex_on_Ioi_asymptotic_slope 0 id (convexOn_id (convex_Ioi 0))

-- Zone 7: Sensitivity Counterexample
/--
Sensitivity Counterexample: Dropping boundedness above allows non-constant convex functions
on `ℝ`, such as `f(x) = x`.
-/
theorem counterexample_unbounded_convex_not_const :
    ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ ¬ ∀ x y : ℝ, f x = f y := by
  refine ⟨id, convexOn_id convex_univ, ?_⟩
  intro h
  have : (0 : ℝ) = 1 := h 0 1
  norm_num at this

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
