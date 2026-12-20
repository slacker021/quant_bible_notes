-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Compact

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 3 - Mean Value Theorems
# Target: Darboux's Intermediate-Value Theorem for Derivatives
# Markdown Proof: [[Proof of Darboux's Intermediate-Value Theorem for Derivatives]]
# Primary Source: Standard Real Analysis (Module 5, Ch. 3, Darboux's Theorem)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3

-- Zone 4: Helper Lemma for the Increasing-Slope Case
private lemma darboux_aux
    (f : ℝ → ℝ)
    (a b c : ℝ)
    (hab : a < b)
    (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (ha : deriv f a < c)
    (hb : c < deriv f b) :
    ∃ ξ ∈ Set.Ioo a b, deriv f ξ = c := by
  let g : ℝ → ℝ := fun x => f x - c * x
  have hg_diff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ g x := fun x hx =>
    (hdiff x hx).sub ((differentiableAt_const c).mul differentiableAt_id)
  have hg_cont : ContinuousOn g (Set.Icc a b) := fun x hx =>
    (hg_diff x hx).continuousAt.continuousWithinAt
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hab.le⟩
  obtain ⟨ξ, hξ_mem, hξ_min⟩ := isCompact_Icc.exists_isMinOn hne hg_cont
  have hderiv_g : ∀ x ∈ Set.Icc a b, deriv g x = deriv f x - c := by
    intro x hx
    have hd : HasDerivAt g (deriv f x - c) x :=
      (hdiff x hx).hasDerivAt.fun_sub (by simpa using (hasDerivAt_id x).const_mul c)
    exact hd.deriv
  have hξ_ne_a : ξ ≠ a := by
    intro h_eq
    have hda : HasDerivAt g (deriv f a - c) a := by
      have hd := (hg_diff a (Set.left_mem_Icc.mpr hab.le)).hasDerivAt
      rwa [hderiv_g a (Set.left_mem_Icc.mpr hab.le)] at hd
    have hneg : deriv f a - c < 0 := sub_neg.mpr ha
    have hslope := hda.tendsto_slope_zero_right
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), (t⁻¹ • (g (a + t) - g a)) < 0 :=
      hslope.eventually (gt_mem_nhds hneg)
    have hsmall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < b - a :=
      nhdsWithin_le_nhds (gt_mem_nhds (sub_pos.mpr hab))
    have hpos : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, ht_neg, ht_lt, ht_pos⟩ := (hev.and (hsmall.and hpos)).exists
    have hmem : a + t ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hge : 0 ≤ g (a + t) - g a := by
      have hmin := hξ_min hmem
      rw [h_eq] at hmin
      exact sub_nonneg.mpr hmin
    have hnonneg : 0 ≤ t⁻¹ • (g (a + t) - g a) := by
      rw [smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr ht_pos.le) hge
    linarith
  have hξ_ne_b : ξ ≠ b := by
    intro h_eq
    have hdb : HasDerivAt g (deriv f b - c) b := by
      have hd := (hg_diff b (Set.right_mem_Icc.mpr hab.le)).hasDerivAt
      rwa [hderiv_g b (Set.right_mem_Icc.mpr hab.le)] at hd
    have hpos_d : 0 < deriv f b - c := sub_pos.mpr hb
    have hslope := hdb.tendsto_slope_zero_left
    have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), 0 < t⁻¹ • (g (b + t) - g b) :=
      hslope.eventually (lt_mem_nhds hpos_d)
    have hsmall : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), a - b < t :=
      nhdsWithin_le_nhds (lt_mem_nhds (sub_neg.mpr hab))
    have hneg_t : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ht_pos_s, ht_gt, ht_neg⟩ := (hev.and (hsmall.and hneg_t)).exists
    have hmem : b + t ∈ Set.Icc a b := ⟨by linarith, by linarith⟩
    have hge : 0 ≤ g (b + t) - g b := by
      have hmin := hξ_min hmem
      rw [h_eq] at hmin
      exact sub_nonneg.mpr hmin
    have hnonpos : t⁻¹ • (g (b + t) - g b) ≤ 0 := by
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht_neg.le) hge
    linarith
  have hξ_ioo : ξ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hξ_mem.1 hξ_ne_a.symm, lt_of_le_of_ne hξ_mem.2 hξ_ne_b⟩
  refine ⟨ξ, hξ_ioo, ?_⟩
  have hlocal : IsLocalMin g ξ := hξ_min.isLocalMin (Icc_mem_nhds hξ_ioo.1 hξ_ioo.2)
  have hzero : deriv g ξ = 0 := hlocal.deriv_eq_zero
  rw [hderiv_g ξ hξ_mem] at hzero
  linarith

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**Darboux's Intermediate-Value Theorem for Derivatives.** Let `f : ℝ → ℝ` be differentiable
at every point of a non-degenerate closed interval `[a, b]` with `a < b`. If `c : ℝ` lies
strictly between `deriv f a` and `deriv f b`, then there exists `ξ ∈ (a, b)` such that
`deriv f ξ = c`.
-/
theorem darboux_intermediate_value
    (f : ℝ → ℝ)
    (a b c : ℝ)
    (hab : a < b)
    (hdiff : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x)
    (hc : (deriv f a < c ∧ c < deriv f b) ∨ (deriv f b < c ∧ c < deriv f a)) :
    ∃ ξ ∈ Set.Ioo a b, deriv f ξ = c := by
  rcases hc with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact darboux_aux f a b c hab hdiff ha hb
  · have hdiff_neg : ∀ x ∈ Set.Icc a b, DifferentiableAt ℝ (fun y => -f y) x :=
      fun x hx => (hdiff x hx).neg
    have hneg_eq : ∀ x ∈ Set.Icc a b, deriv (fun y => -f y) x = -deriv f x := fun x hx =>
      ((hdiff x hx).hasDerivAt.neg).deriv
    have ha_neg : deriv (fun y => -f y) a < -c := by
      rw [hneg_eq a (Set.left_mem_Icc.mpr hab.le)]; linarith
    have hb_neg : -c < deriv (fun y => -f y) b := by
      rw [hneg_eq b (Set.right_mem_Icc.mpr hab.le)]; linarith
    obtain ⟨ξ, hξ, hderiv⟩ := darboux_aux (fun y => -f y) a b (-c) hab hdiff_neg ha_neg hb_neg
    refine ⟨ξ, hξ, ?_⟩
    rw [hneg_eq ξ (Set.Ioo_subset_Icc_self hξ)] at hderiv
    linarith

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `darboux_intermediate_value` are jointly satisfiable on `[0, 1]`
with the non-linear function `f x = x * x` and intermediate value `c = 1`.
-/
lemma darboux_intermediate_value_witness :
    ∃ (f : ℝ → ℝ) (a b c : ℝ),
      a < b ∧
      (∀ x ∈ Set.Icc a b, DifferentiableAt ℝ f x) ∧
      ((deriv f a < c ∧ c < deriv f b) ∨ (deriv f b < c ∧ c < deriv f a)) := by
  refine ⟨fun x => x * x, 0, 1, 1, by norm_num, ?_, Or.inl ?_⟩
  · intro x _
    exact differentiableAt_id.mul differentiableAt_id
  · have hda : deriv (fun x : ℝ => x * x) 0 = 0 := by
      simp
    have hdb : deriv (fun x : ℝ => x * x) 1 = 2 := by
      simp
      norm_num
    rw [hda, hdb]
    constructor <;> norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.darboux_intermediate_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_intermediate_value

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3.darboux_intermediate_value_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms darboux_intermediate_value_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter3
