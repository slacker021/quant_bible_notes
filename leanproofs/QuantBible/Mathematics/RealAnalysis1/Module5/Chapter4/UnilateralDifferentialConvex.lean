-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Countable

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Curve Sketching and Differential Analysis
# Target: Unilateral Differential Structure of Convex Functions
# Markdown Proof: [[Proof of Unilateral Differential Structure of Convex Functions]]
# Signature Fidelity Note: An open interval $(a, b) \subset \mathbb{R}$ with
  $-\infty \le a < b \le +\infty$ is represented by `s : Set ℝ` with `hs_open : IsOpen s`
  and `hs_conv : Convex ℝ s`. The left and right difference quotients at `x` are defined
  via `leftDiffQuot f x k := (f x - f (x - k)) / k` and
  `rightDiffQuot f x h := (f (x + h) - f x) / h`, and the unilateral derivatives are
  defined as `leftDeriv f s x := sSup {leftDiffQuot f x k | k > 0 ∧ x - k ∈ s}` and
  `rightDeriv f s x := sInf {rightDiffQuot f x h | h > 0 ∧ x + h ∈ s}`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

open Filter Topology Set

-- Zone 3: Shared Definitions & Helpers

/-- Right difference quotient `(f (x + h) - f x) / h`. -/
noncomputable def rightDiffQuot (f : ℝ → ℝ) (x h : ℝ) : ℝ :=
  (f (x + h) - f x) / h

/-- Left difference quotient `(f x - f (x - k)) / k`. -/
noncomputable def leftDiffQuot (f : ℝ → ℝ) (x k : ℝ) : ℝ :=
  (f x - f (x - k)) / k

/-- Right derivative as the infimum of right difference quotients over `s`. -/
noncomputable def rightDeriv (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) : ℝ :=
  sInf (rightDiffQuot f x '' {h : ℝ | 0 < h ∧ x + h ∈ s})

/-- Left derivative as the supremum of left difference quotients over `s`. -/
noncomputable def leftDeriv (f : ℝ → ℝ) (s : Set ℝ) (x : ℝ) : ℝ :=
  sSup (leftDiffQuot f x '' {k : ℝ | 0 < k ∧ x - k ∈ s})

/-- Fundamental three-point chord slope inequality for convex functions on `s`. -/
private lemma chord_slope_le_of_convexOn
    {s : Set ℝ} {f : ℝ → ℝ} (hconv : ConvexOn ℝ s f)
    {u v w : ℝ} (hu : u ∈ s) (hw : w ∈ s) (huv : u < v) (hvw : v < w) :
    (f v - f u) / (v - u) ≤ (f w - f v) / (w - v) := by
  have hpos_uw : 0 < w - u := sub_pos.mpr (lt_trans huv hvw)
  have hpos_uv : 0 < v - u := sub_pos.mpr huv
  have hpos_vw : 0 < w - v := sub_pos.mpr hvw
  let a : ℝ := (w - v) / (w - u)
  let b : ℝ := (v - u) / (w - u)
  have ha : 0 ≤ a := div_nonneg (le_of_lt hpos_vw) (le_of_lt hpos_uw)
  have hb : 0 ≤ b := div_nonneg (le_of_lt hpos_uv) (le_of_lt hpos_uw)
  have hab : a + b = 1 := by
    dsimp only [a, b]
    field_simp [ne_of_gt hpos_uw]
    ring
  have hcomb : a • u + b • w = v := by
    dsimp only [a, b, smul_eq_mul]
    field_simp [ne_of_gt hpos_uw]
    ring
  have hineq : f v ≤ a * f u + b * f w := by
    rw [← hcomb]
    simpa [smul_eq_mul] using hconv.2 hu hw ha hb hab
  have hmul : f v * (w - u) ≤ (w - v) * f u + (v - u) * f w := by
    have : f v ≤ ((w - v) * f u + (v - u) * f w) / (w - u) := by
      convert hineq using 1
      dsimp only [a, b]
      ring
    exact (le_div_iff₀ hpos_uw).mp this
  rw [div_le_div_iff₀ hpos_uv hpos_vw]
  linarith

/-- Left difference quotient is bounded above by any right difference quotient. -/
private lemma leftDiffQuot_le_rightDiffQuot
    {s : Set ℝ} {f : ℝ → ℝ} (hconv : ConvexOn ℝ s f)
    {x h k : ℝ} (hh : 0 < h) (hk : 0 < k)
    (hxh : x + h ∈ s) (hxk : x - k ∈ s) :
    leftDiffQuot f x k ≤ rightDiffQuot f x h := by
  have h := chord_slope_le_of_convexOn hconv hxk hxh (v := x) (by linarith) (by linarith)
  simpa [leftDiffQuot, rightDiffQuot] using h

/-- Right difference quotient is non-decreasing in `h > 0`. -/
private lemma rightDiffQuot_mono
    {s : Set ℝ} {f : ℝ → ℝ} (hconv : ConvexOn ℝ s f)
    {x h₁ h₂ : ℝ} (hx : x ∈ s) (h₁_pos : 0 < h₁) (h₁₂ : h₁ ≤ h₂) (hx₂ : x + h₂ ∈ s) :
    rightDiffQuot f x h₁ ≤ rightDiffQuot f x h₂ := by
  rcases eq_or_lt_of_le h₁₂ with rfl | hlt
  · exact le_rfl
  · have hpos1 : 0 < h₁ := h₁_pos
    have hpos2 : 0 < h₂ := lt_trans h₁_pos hlt
    have h := chord_slope_le_of_convexOn hconv hx hx₂ (v := x + h₁)
      (by linarith) (by linarith)
    have hmul : (f (x + h₁) - f x) * (h₂ - h₁) ≤ (f (x + h₂) - f (x + h₁)) * h₁ := by
      have := (div_le_div_iff₀ (by linarith : 0 < x + h₁ - x)
        (by linarith : 0 < x + h₂ - (x + h₁))).mp h
      linarith
    dsimp only [rightDiffQuot]
    rw [div_le_div_iff₀ hpos1 hpos2]
    linarith

/-- Left difference quotient is non-increasing in `k > 0`. -/
private lemma leftDiffQuot_antitone
    {s : Set ℝ} {f : ℝ → ℝ} (hconv : ConvexOn ℝ s f)
    {x k₁ k₂ : ℝ} (hx : x ∈ s) (k₁_pos : 0 < k₁) (k₁₂ : k₁ ≤ k₂) (hx₂ : x - k₂ ∈ s) :
    leftDiffQuot f x k₂ ≤ leftDiffQuot f x k₁ := by
  rcases eq_or_lt_of_le k₁₂ with rfl | hlt
  · exact le_rfl
  · have hpos1 : 0 < k₁ := k₁_pos
    have hpos2 : 0 < k₂ := lt_trans k₁_pos hlt
    have h := chord_slope_le_of_convexOn hconv hx₂ hx (v := x - k₁)
      (by linarith) (by linarith)
    have hmul : (f (x - k₁) - f (x - k₂)) * k₁ ≤ (f x - f (x - k₁)) * (k₂ - k₁) := by
      have := (div_le_div_iff₀ (by linarith : 0 < x - k₁ - (x - k₂))
        (by linarith : 0 < x - (x - k₁))).mp h
      linarith
    dsimp only [leftDiffQuot]
    rw [div_le_div_iff₀ hpos2 hpos1]
    linarith

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)

/--
Proposition 1: For a convex function `f` on an open convex set `s ⊆ ℝ`, at every `x ∈ s`,
the unilateral derivatives `leftDeriv f s x` and `rightDeriv f s x` exist as finite real
limits of the left and right difference quotients as `h → 0⁺`, and satisfy
`leftDeriv f s x ≤ rightDeriv f s x`.
-/
theorem unilateral_derivatives_exist
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hconv : ConvexOn ℝ s f)
    {x : ℝ} (hx : x ∈ s) :
    Tendsto (leftDiffQuot f x) (𝓝[>] 0) (𝓝 (leftDeriv f s x)) ∧
    Tendsto (rightDiffQuot f x) (𝓝[>] 0) (𝓝 (rightDeriv f s x)) ∧
    leftDeriv f s x ≤ rightDeriv f s x := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hs_open x hx
  have hmem_plus : ∀ {h : ℝ}, 0 < h → h < δ → x + h ∈ s := fun {h} hh hlt =>
    hδ_sub (by simp [Metric.mem_ball, abs_of_pos hh, hlt])
  have hmem_minus : ∀ {k : ℝ}, 0 < k → k < δ → x - k ∈ s := fun {k} hk hlt =>
    hδ_sub (by simp [Metric.mem_ball, abs_of_pos hk, hlt])
  let SR : Set ℝ := rightDiffQuot f x '' {h : ℝ | 0 < h ∧ x + h ∈ s}
  let SL : Set ℝ := leftDiffQuot f x '' {k : ℝ | 0 < k ∧ x - k ∈ s}
  have hSR_ne : SR.Nonempty := ⟨rightDiffQuot f x (δ / 2), δ / 2, ⟨by linarith, hmem_plus (by linarith) (by linarith)⟩, rfl⟩
  have hSL_ne : SL.Nonempty := ⟨leftDiffQuot f x (δ / 2), δ / 2, ⟨by linarith, hmem_minus (by linarith) (by linarith)⟩, rfl⟩
  have hSR_bdd : BddBelow SR := by
    refine ⟨leftDiffQuot f x (δ / 2), ?_⟩
    rintro _ ⟨h, ⟨hh, hxh⟩, rfl⟩
    exact leftDiffQuot_le_rightDiffQuot hconv hh (by linarith) hxh (hmem_minus (by linarith) (by linarith))
  have hSL_bdd : BddAbove SL := by
    refine ⟨rightDiffQuot f x (δ / 2), ?_⟩
    rintro _ ⟨k, ⟨hk, hxk⟩, rfl⟩
    exact leftDiffQuot_le_rightDiffQuot hconv (by linarith) hk (hmem_plus (by linarith) (by linarith)) hxk
  have h_le : leftDeriv f s x ≤ rightDeriv f s x := by
    apply csSup_le hSL_ne
    rintro _ ⟨k, ⟨hk, hxk⟩, rfl⟩
    apply le_csInf hSR_ne
    rintro _ ⟨h, ⟨hh, hxh⟩, rfl⟩
    exact leftDiffQuot_le_rightDiffQuot hconv hh hk hxh hxk
  have h_tendsto_right : Tendsto (rightDiffQuot f x) (𝓝[>] 0) (𝓝 (rightDeriv f s x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨h₀, ⟨hh₀, hxh₀⟩, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hSR_ne (lt_add_of_pos_right (rightDeriv f s x) hε)
    have hmem : Set.Ioo 0 (min δ h₀) ∈ 𝓝[>] 0 :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio (min δ h₀), isOpen_Iio.mem_nhds (lt_min hδ_pos hh₀), fun z hz => ⟨hz.2, hz.1⟩⟩
    filter_upwards [hmem] with h hh
    have hh_pos : 0 < h := hh.1
    have hh_lt_δ : h < δ := lt_of_lt_of_le hh.2 (min_le_left _ _)
    have hh_lt_h₀ : h < h₀ := lt_of_lt_of_le hh.2 (min_le_right _ _)
    have hge : rightDeriv f s x ≤ rightDiffQuot f x h :=
      csInf_le hSR_bdd ⟨h, ⟨hh_pos, hmem_plus hh_pos hh_lt_δ⟩, rfl⟩
    have hle : rightDiffQuot f x h ≤ rightDiffQuot f x h₀ :=
      rightDiffQuot_mono hconv hx hh_pos (le_of_lt hh_lt_h₀) hxh₀
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith
  have h_tendsto_left : Tendsto (leftDiffQuot f x) (𝓝[>] 0) (𝓝 (leftDeriv f s x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨k₀, ⟨hk₀, hxk₀⟩, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hSL_ne (sub_lt_self (leftDeriv f s x) hε)
    have hmem : Set.Ioo 0 (min δ k₀) ∈ 𝓝[>] 0 :=
      mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
        ⟨Set.Iio (min δ k₀), isOpen_Iio.mem_nhds (lt_min hδ_pos hk₀), fun z hz => ⟨hz.2, hz.1⟩⟩
    filter_upwards [hmem] with k hk
    have hk_pos : 0 < k := hk.1
    have hk_lt_δ : k < δ := lt_of_lt_of_le hk.2 (min_le_left _ _)
    have hk_lt_k₀ : k < k₀ := lt_of_lt_of_le hk.2 (min_le_right _ _)
    have hle : leftDiffQuot f x k ≤ leftDeriv f s x :=
      le_csSup hSL_bdd ⟨k, ⟨hk_pos, hmem_minus hk_pos hk_lt_δ⟩, rfl⟩
    have hge : leftDiffQuot f x k₀ ≤ leftDiffQuot f x k :=
      leftDiffQuot_antitone hconv hx hk_pos (le_of_lt hk_lt_k₀) hxk₀
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  exact ⟨h_tendsto_left, h_tendsto_right, h_le⟩

/--
Proposition 2: Fundamental chaining of unilateral derivatives and chord slopes between
any two points `x₁ < x₂` in an open convex set `s`.
-/
theorem unilateral_derivatives_chaining
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hconv : ConvexOn ℝ s f)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ s) (hx₂ : x₂ ∈ s) (hlt : x₁ < x₂) :
    leftDeriv f s x₁ ≤ rightDeriv f s x₁ ∧
    rightDeriv f s x₁ ≤ (f x₂ - f x₁) / (x₂ - x₁) ∧
    (f x₂ - f x₁) / (x₂ - x₁) ≤ leftDeriv f s x₂ ∧
    leftDeriv f s x₂ ≤ rightDeriv f s x₂ := by
  have h1 := (unilateral_derivatives_exist s f hs_open hconv hx₁).2.2
  have h4 := (unilateral_derivatives_exist s f hs_open hconv hx₂).2.2
  have h2 : rightDeriv f s x₁ ≤ (f x₂ - f x₁) / (x₂ - x₁) := by
    let SR₁ : Set ℝ := rightDiffQuot f x₁ '' {h : ℝ | 0 < h ∧ x₁ + h ∈ s}
    have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have hmem : (f x₂ - f x₁) / (x₂ - x₁) ∈ SR₁ := by
      refine ⟨x₂ - x₁, ⟨hpos, by simpa using hx₂⟩, ?_⟩
      simp [rightDiffQuot]
    have hbdd : BddBelow SR₁ := by
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hs_open x₁ hx₁
      have hxk : x₁ - δ / 2 ∈ s :=
        hδ_sub (by simp [Metric.mem_ball, abs_of_pos hδ_pos]; linarith)
      refine ⟨leftDiffQuot f x₁ (δ / 2), ?_⟩
      rintro _ ⟨h, ⟨hh, hxh⟩, rfl⟩
      exact leftDiffQuot_le_rightDiffQuot hconv hh (by linarith) hxh hxk
    exact csInf_le hbdd hmem
  have h3 : (f x₂ - f x₁) / (x₂ - x₁) ≤ leftDeriv f s x₂ := by
    let SL₂ : Set ℝ := leftDiffQuot f x₂ '' {k : ℝ | 0 < k ∧ x₂ - k ∈ s}
    have hpos : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have hmem : (f x₂ - f x₁) / (x₂ - x₁) ∈ SL₂ := by
      refine ⟨x₂ - x₁, ⟨hpos, by simpa using hx₁⟩, ?_⟩
      simp [leftDiffQuot]
    have hbdd : BddAbove SL₂ := by
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hs_open x₂ hx₂
      have hxh : x₂ + δ / 2 ∈ s :=
        hδ_sub (by simp [Metric.mem_ball, abs_of_pos hδ_pos]; linarith)
      refine ⟨rightDiffQuot f x₂ (δ / 2), ?_⟩
      rintro _ ⟨k, ⟨hk, hxk⟩, rfl⟩
      exact leftDiffQuot_le_rightDiffQuot hconv (by linarith) hk hxh hxk
    exact le_csSup hbdd hmem
  exact ⟨h1, h2, h3, h4⟩

/--
Proposition 3: The set of singular points `{x ∈ s | leftDeriv f s x < rightDeriv f s x}`
of a convex function on an open convex set `s ⊆ ℝ` is at most countable.
-/
theorem convexOn_singular_points_countable
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hconv : ConvexOn ℝ s f) :
    {x ∈ s | leftDeriv f s x < rightDeriv f s x}.Countable := by
  let S : Set ℝ := {x ∈ s | leftDeriv f s x < rightDeriv f s x}
  have hchoose : ∀ x : S, ∃ q : ℚ, leftDeriv f s x.val < q ∧ (q : ℝ) < rightDeriv f s x.val :=
    fun x => exists_rat_btwn x.property.2
  choose φ hφ using hchoose
  have hinj : Function.Injective φ := by
    intro x₁ x₂ heq
    by_contra hne
    have hne_val : x₁.val ≠ x₂.val := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · have hchain :=
        unilateral_derivatives_chaining s f hs_open hconv x₁.property.1 x₂.property.1 hlt
      have h1 : (φ x₁ : ℝ) < rightDeriv f s x₁.val := (hφ x₁).2
      have h2 : leftDeriv f s x₂.val < (φ x₂ : ℝ) := (hφ x₂).1
      rw [heq] at h1
      linarith [hchain.2.1, hchain.2.2.1]
    · have hchain :=
        unilateral_derivatives_chaining s f hs_open hconv x₂.property.1 x₁.property.1 hgt
      have h1 : (φ x₂ : ℝ) < rightDeriv f s x₂.val := (hφ x₂).2
      have h2 : leftDeriv f s x₁.val < (φ x₁ : ℝ) := (hφ x₁).1
      rw [heq] at h2
      linarith [hchain.2.1, hchain.2.2.1]
  exact Set.countable_coe_iff.mp (hinj.countable)

-- Zone 6: Non-Vacuity Witness
/-- Concrete witness: `f(x) = |x|` is convex on `Set.univ` and has a strict corner at `x = 0`. -/
lemma abs_convexOn_nonvacuity_witness :
    IsOpen (Set.univ : Set ℝ) ∧
    ConvexOn ℝ Set.univ (fun x : ℝ => |x|) ∧
    {x ∈ (Set.univ : Set ℝ) | leftDeriv (fun t : ℝ => |t|) Set.univ x < rightDeriv (fun t : ℝ => |t|) Set.univ x}.Countable := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    calc |a • x + b • y|
        = |a * x + b * y| := by simp [smul_eq_mul]
      _ ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by simp [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ = a • |x| + b • |y| := by simp [smul_eq_mul]
  exact ⟨isOpen_univ, hconv, convexOn_singular_points_countable Set.univ (fun x : ℝ => |x|) isOpen_univ hconv⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.unilateral_derivatives_exist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unilateral_derivatives_exist

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.unilateral_derivatives_chaining' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unilateral_derivatives_chaining

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.convexOn_singular_points_countable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms convexOn_singular_points_countable

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
