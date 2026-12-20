-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 3 - The Mean Value Theorems and Applications
# Target: Monotonicity Criterion for Differentiable Functions (Propositions 1–4)
# Markdown Proof: [[Proof of the Monotonicity Criterion for Differentiable Functions]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.11 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `s : Set ℝ` with `hs : Convex ℝ s` represents a connected interval $\langle a, b \rangle$,
  `f : ℝ → ℝ` with `hf : DifferentiableOn ℝ f s` represents a function differentiable on `s`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

open Filter Topology

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Proposition 1 (Monotonicity Criterion, Non-Decreasing):
If `s ⊆ ℝ` is convex (a connected interval) and `f : ℝ → ℝ` is differentiable on `s`,
then `f` is non-decreasing on `s` if and only if `derivWithin f s x ≥ 0` for all `x ∈ s`.
-/
theorem monotonicity_criterion_nondecreasing
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) :
    MonotoneOn f s ↔ ∀ x ∈ s, 0 ≤ derivWithin f s x := by
  constructor
  · -- Necessity
    intro hmono x hx
    by_cases hne : (𝓝[s \ {x}] x).NeBot
    · have hslope : ∀ y ∈ s \ {x}, 0 ≤ slope f x y := by
        intro y hy
        rw [slope_def_field]
        rcases lt_or_gt_of_ne hy.2 with hlt | hgt
        · exact div_nonneg_of_nonpos
            (sub_nonpos.mpr (hmono hy.1 hx hlt.le))
            (sub_nonpos.mpr hlt.le)
        · exact div_nonneg
            (sub_nonneg.mpr (hmono hx hy.1 hgt.le))
            (sub_nonneg.mpr hgt.le)
      have htend : Tendsto (slope f x) (𝓝[s \ {x}] x) (𝓝 (derivWithin f s x)) := by
        rw [← hasDerivWithinAt_iff_tendsto_slope]
        exact (hf x hx).hasDerivWithinAt
      have : (𝓝[s \ {x}] x).NeBot := hne
      exact ge_of_tendsto htend (eventually_of_mem self_mem_nhdsWithin hslope)
    · have hsub : ∀ y ∈ s, y = x := by
        by_contra hall
        push Not at hall
        obtain ⟨y, hy, hyx⟩ := hall
        have hI : Set.uIcc x y ⊆ s := by
          rcases lt_or_gt_of_ne hyx with hlt | hgt
          · rw [Set.uIcc_of_ge hlt.le]
            exact hs.ordConnected.out hy hx
          · rw [Set.uIcc_of_le hgt.le]
            exact hs.ordConnected.out hx hy
        apply hne
        rw [Filter.neBot_iff]
        intro hbot
        have hmem : (s \ {x})ᶜ ∈ 𝓝 x := by
          have : ∅ ∈ 𝓝[s \ {x}] x := by rw [hbot]; trivial
          obtain ⟨u, hu, hsubu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp this
          exact Filter.mem_of_superset hu (fun z hz hzs => hsubu ⟨hz, hzs⟩)
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hmem
        rcases lt_or_gt_of_ne hyx with hlt | hgt
        · let z := max y (x - ε / 2)
          have hz_lt : z < x := max_lt hlt (by linarith)
          have hz_mem : z ∈ s := hI (by
            rw [Set.uIcc_of_ge hlt.le]
            exact ⟨le_max_left _ _, hz_lt.le⟩)
          have hz_ball : z ∈ Metric.ball x ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)]
            have : x - ε / 2 ≤ z := le_max_right _ _
            linarith
          exact hball hz_ball ⟨hz_mem, ne_of_lt hz_lt⟩
        · let z := min y (x + ε / 2)
          have hz_gt : x < z := lt_min hgt (by linarith)
          have hz_mem : z ∈ s := hI (by
            rw [Set.uIcc_of_le hgt.le]
            exact ⟨hz_gt.le, min_le_left _ _⟩)
          have hz_ball : z ∈ Metric.ball x ε := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)]
            have : z ≤ x + ε / 2 := min_le_right _ _
            linarith
          exact hball hz_ball ⟨hz_mem, ne_of_gt hz_gt⟩
      have hseq : s = {x} :=
        Set.Subset.antisymm (fun y hy => hsub y hy) (Set.singleton_subset_iff.mpr hx)
      rw [hseq]
      simp [derivWithin, fderivWithin]
  · -- Sufficiency
    intro hderiv x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_refl _
    · have hIcc : Set.Icc x y ⊆ s := hs.ordConnected.out hx hy
      have hIoo : Set.Ioo x y ⊆ s := Set.Ioo_subset_Icc_self.trans hIcc
      have hcont : ContinuousOn f (Set.Icc x y) := (hf.mono hIcc).continuousOn
      have hdiff_open : DifferentiableOn ℝ f (Set.Ioo x y) := hf.mono hIoo
      obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff_open
      have hc_s : c ∈ s := hIoo hc
      have hdeq : deriv f c = derivWithin f s c :=
        ((hf c hc_s).hasDerivWithinAt.mono hIoo).hasDerivAt
          (isOpen_Ioo.mem_nhds hc) |>.deriv.symm
          |> fun h => by
            have hd := (hf c hc_s).hasDerivWithinAt
            exact (hd.hasDerivAt (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hc) hIoo)).deriv
      have hc_nonneg : 0 ≤ deriv f c := by
        rw [hdeq]
        exact hderiv c hc_s
      have hpos : 0 < y - x := sub_pos.mpr hlt
      have hsub_nonneg : 0 ≤ f y - f x := by
        rw [hslope] at hc_nonneg
        exact (div_nonneg_iff.mp hc_nonneg).resolve_right (fun h => not_le_of_gt hpos h.2) |>.1
      linarith

/--
Proposition 2 (Monotonicity Criterion, Non-Increasing):
If `s ⊆ ℝ` is convex and `f : ℝ → ℝ` is differentiable on `s`,
then `f` is non-increasing on `s` if and only if `derivWithin f s x ≤ 0` for all `x ∈ s`.
-/
theorem monotonicity_criterion_nonincreasing
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) :
    AntitoneOn f s ↔ ∀ x ∈ s, derivWithin f s x ≤ 0 := by
  have hiff := monotonicity_criterion_nondecreasing s (fun x => -f x) hs hf.neg
  have hmono : AntitoneOn f s ↔ MonotoneOn (fun x => -f x) s := by
    constructor <;> intro h x hx y hy hxy
    · exact neg_le_neg (h hx hy hxy)
    · exact neg_le_neg_iff.mp (h hx hy hxy)
  have hneg_eq : ∀ x, derivWithin (fun y => -f y) s x = -derivWithin f s x := by
    intro x
    exact derivWithin.neg (f := f) (s := s) (x := x)
  rw [hmono, hiff]
  constructor
  · intro h x hx
    have hneg := h x hx
    rw [hneg_eq] at hneg
    linarith
  · intro h x hx
    rw [hneg_eq]
    linarith [h x hx]

/--
Proposition 3 (Monotonicity Criterion, Strictly Increasing):
If `s ⊆ ℝ` is convex, `f : ℝ → ℝ` is differentiable on `s`, and
`derivWithin f s x > 0` for all `x ∈ s`, then `f` is strictly increasing on `s`.
-/
theorem monotonicity_criterion_strictly_increasing
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hderiv : ∀ x ∈ s, 0 < derivWithin f s x) :
    StrictMonoOn f s := by
  intro x hx y hy hlt
  have hIcc : Set.Icc x y ⊆ s := hs.ordConnected.out hx hy
  have hIoo : Set.Ioo x y ⊆ s := Set.Ioo_subset_Icc_self.trans hIcc
  have hcont : ContinuousOn f (Set.Icc x y) := (hf.mono hIcc).continuousOn
  have hdiff_open : DifferentiableOn ℝ f (Set.Ioo x y) := hf.mono hIoo
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope f hlt hcont hdiff_open
  have hc_s : c ∈ s := hIoo hc
  have hdeq : deriv f c = derivWithin f s c :=
    ((hf c hc_s).hasDerivWithinAt.hasDerivAt
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hc) hIoo)).deriv
  have hc_pos : 0 < deriv f c := by
    rw [hdeq]
    exact hderiv c hc_s
  have hpos : 0 < y - x := sub_pos.mpr hlt
  have hsub_pos : 0 < f y - f x := by
    rw [hslope] at hc_pos
    exact (div_pos_iff.mp hc_pos).resolve_right (fun h => not_lt_of_gt hpos h.2) |>.1
  linarith

/--
Proposition 4 (Monotonicity Criterion, Strictly Decreasing):
If `s ⊆ ℝ` is convex, `f : ℝ → ℝ` is differentiable on `s`, and
`derivWithin f s x < 0` for all `x ∈ s`, then `f` is strictly decreasing on `s`.
-/
theorem monotonicity_criterion_strictly_decreasing
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s)
    (hderiv : ∀ x ∈ s, derivWithin f s x < 0) :
    StrictAntiOn f s := by
  have hsm := monotonicity_criterion_strictly_increasing s (fun x => -f x) hs hf.neg
    (fun x hx => by
      rw [show derivWithin (fun y => -f y) s x = -derivWithin f s x from
        derivWithin.neg (f := f) (s := s) (x := x)]
      linarith [hderiv x hx])
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (hsm hx hy hxy)

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `monotonicity_criterion_strictly_increasing` (and hence
all four propositions) are jointly satisfiable by a non-constant differentiable function
on a non-degenerate convex interval.
-/
lemma monotonicity_criterion_witness :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      Convex ℝ s ∧
      DifferentiableOn ℝ f s ∧
      (∀ x ∈ s, 0 < derivWithin f s x) ∧
      (∃ x₁ ∈ s, ∃ x₂ ∈ s, x₁ < x₂ ∧ f x₁ < f x₂) := by
  refine ⟨Set.univ, fun x => x, convex_univ, differentiableOn_id, ?_,
    ⟨0, Set.mem_univ 0, 1, Set.mem_univ 1, by norm_num, by norm_num⟩⟩
  intro x _
  rw [derivWithin_univ, deriv_id'']
  norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.monotonicity_criterion_nondecreasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_criterion_nondecreasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.monotonicity_criterion_nonincreasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_criterion_nonincreasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.monotonicity_criterion_strictly_increasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_criterion_strictly_increasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.monotonicity_criterion_strictly_decreasing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_criterion_strictly_decreasing

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.monotonicity_criterion_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms monotonicity_criterion_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
